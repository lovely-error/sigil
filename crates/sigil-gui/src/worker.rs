use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{mpsc, Arc};
use std::thread::JoinHandle;
use std::time::Instant;

use eframe::egui;
use sigil_neo::check::{
    Checker, DefFingerprint, ItemCheckReport, ItemCheckpoint, ItemDeps, ItemStatus,
    ScratchpadOutput, ScratchpadQuery,
};
use sigil_neo::core::RewriteTable;
use sigil_neo::parser::{parse_item, SItem};

const WORKER_STACK_BYTES: usize = 256 * 1024 * 1024;

#[derive(Debug, Clone)]
pub enum WorkerCmd {
    LoadAll {
        sources: Vec<String>,
        generation: u64,
    },
    EditAt {
        index: usize,
        sources: Vec<String>,
        generation: u64,
        check_downstream: bool,
    },
    CheckUpTo {
        end_inclusive: usize,
        sources: Vec<String>,
        generation: u64,
    },
    RunScratchpad {
        at_index: usize,
        hole_index: Option<usize>,
        sources: Vec<String>,
        query: ScratchpadQuery,
        request_id: u64,
    },
    Shutdown,
}

#[derive(Debug, Clone)]
pub enum WorkerEvent {
    ItemResult {
        index: usize,
        generation: u64,
        def_slot: Option<usize>,
        report: ItemCheckReport,
        scope_preview: Vec<(String, Option<String>, bool)>,
        active_rewrites: Vec<String>,
        elapsed_ms: u64,
    },
    MarkedStale {
        indices: Vec<usize>,
        generation: u64,
    },
    BatchDone {
        generation: u64,
    },
    ScratchpadResult {
        request_id: u64,
        output: Result<ScratchpadOutput, String>,
        elapsed_ms: u64,
    },
}

pub struct WorkerHandle {
    cmd_tx: mpsc::Sender<WorkerCmd>,
    evt_rx: mpsc::Receiver<WorkerEvent>,
    latest_gen: Arc<AtomicU64>,
    join: Option<JoinHandle<()>>,
}

impl WorkerHandle {
    pub fn spawn(egui_ctx: Option<egui::Context>) -> Self {
        let (cmd_tx, cmd_rx) = mpsc::channel::<WorkerCmd>();
        let (evt_tx, evt_rx) = mpsc::channel::<WorkerEvent>();
        let latest_gen = Arc::new(AtomicU64::new(0));
        let worker_gen = Arc::clone(&latest_gen);

        let builder = std::thread::Builder::new()
            .name("sigil-gui-checker".to_string())
            .stack_size(WORKER_STACK_BYTES);
        let join = builder
            .spawn(move || worker_loop(cmd_rx, evt_tx, worker_gen, egui_ctx))
            .expect("failed to spawn sigil-gui-checker worker thread");

        Self {
            cmd_tx,
            evt_rx,
            latest_gen,
            join: Some(join),
        }
    }

    pub fn next_generation(&self) -> u64 {
        self.latest_gen.fetch_add(1, Ordering::SeqCst) + 1
    }

    pub fn send(&self, cmd: WorkerCmd) {
        let _ = self.cmd_tx.send(cmd);
    }

    pub fn try_recv(&self) -> Option<WorkerEvent> {
        self.evt_rx.try_recv().ok()
    }
}

impl Drop for WorkerHandle {
    fn drop(&mut self) {
        let _ = self.cmd_tx.send(WorkerCmd::Shutdown);
        if let Some(j) = self.join.take() {
            let _ = j.join();
        }
    }
}

#[derive(Debug, Clone)]
struct ItemMeta {
    is_rewrite: bool,
    def_slot: Option<usize>,
    defs_before: usize,
    rules_before: RewriteTable,
    deps: ItemDeps,
    fingerprint: Option<DefFingerprint>,
    name: String,
    dirty: bool,
}

struct WorkerState {
    checker: Checker,
    checkpoints: Vec<ItemCheckpoint>,
    checked_sources: Vec<String>,
    items: Vec<ItemMeta>,
}

impl WorkerState {
    fn new() -> Self {
        Self {
            checker: Checker::new(),
            checkpoints: Vec::new(),
            checked_sources: Vec::new(),
            items: Vec::new(),
        }
    }

    fn reset(&mut self) {
        self.checker = Checker::new();
        self.checkpoints.clear();
        self.checked_sources.clear();
        self.items.clear();
    }

    fn truncate_to_item(&mut self, index: usize) {
        if index < self.checkpoints.len() {
            let ckpt = self.checkpoints[index];
            self.checker.truncate_to(ckpt);
            self.checkpoints.truncate(index);
            self.checked_sources.truncate(index);
            self.items.truncate(index);
        }
    }

    fn check_one_append(
        &mut self,
        index: usize,
        src: &str,
    ) -> (
        ItemCheckReport,
        Vec<(String, Option<String>, bool)>,
        Vec<String>,
        u64,
    ) {
        let t0 = Instant::now();
        if index < self.checkpoints.len() {
            self.truncate_to_item(index);
        }
        let ckpt = self.checker.item_checkpoint();
        let defs_before = self.checker.gnames.len();
        let rules_before = self.checker.rewrite_table();
        let scope_preview = self.checker.scope_summary();
        let active_rewrites = self.checker.active_rewrite_names();
        self.checkpoints.push(ckpt);
        self.checked_sources.push(src.to_string());

        let (report, is_rewrite, def_slot, fingerprint, name) = match parse_item(src) {
            Ok(item) => {
                let is_rw = matches!(item, SItem::Rewrite { .. });
                let report = self.checker.check_item(item, src);
                let def_slot = if is_rw { None } else { Some(defs_before) };
                let fp = def_slot.and_then(|s| self.checker.def_fingerprint(s));
                let nm = report.name.clone();
                (report, is_rw, def_slot, fp, nm)
            }
            Err(pe) => {
                let nm = format!("<item {}>", index + 1);
                let report = ItemCheckReport {
                    name: nm.clone(),
                    is_rewrite: false,
                    status: ItemStatus::Failed {
                        error: format!("parse error: {}", pe.msg),
                        span: Some(pe.span),
                        rewrite_reject: None,
                    },
                    deps: ItemDeps::default(),
                };
                (report, false, None, None, nm)
            }
        };

        self.items.push(ItemMeta {
            is_rewrite,
            def_slot,
            defs_before,
            rules_before,
            deps: report.deps.clone(),
            fingerprint,
            name,
            dirty: false,
        });

        let elapsed_ms = t0.elapsed().as_millis() as u64;
        (report, scope_preview, active_rewrites, elapsed_ms)
    }

    /// Re-check `index` in place (preserving all downstream def slots).
    /// Returns `(report, scope_preview, active_rewrites, elapsed_ms, newly_dirty_indices)`.
    fn check_def_in_place(
        &mut self,
        index: usize,
        src: &str,
    ) -> (
        ItemCheckReport,
        Vec<(String, Option<String>, bool)>,
        Vec<String>,
        u64,
        Vec<usize>,
    ) {
        let t0 = Instant::now();
        let slot_k = self.items[index].def_slot.expect("def slot");
        let rules_before = self.items[index].rules_before.clone();
        let old_fp = self.items[index].fingerprint.clone();
        let old_name = self.items[index].name.clone();

        let scope_preview = self.checker.scope_summary_up_to(slot_k);
        let active_rewrites: Vec<String> = rules_before
            .rules()
            .iter()
            .map(|r| r.proof_name.clone())
            .collect();

        let report = match parse_item(src) {
            Ok(SItem::Def(d)) => self.checker.check_def_at(slot_k, d, src, &rules_before),
            Ok(SItem::Rewrite { .. }) => unreachable!("handled by fallback"),
            Err(pe) => self.checker.mark_def_parse_failed_at(
                slot_k,
                old_name.clone(),
                format!("parse error: {}", pe.msg),
                Some(pe.span),
            ),
        };

        let new_fp = self.checker.def_fingerprint(slot_k);
        let new_name = report.name.clone();
        self.checked_sources[index] = src.to_string();
        self.items[index].deps = report.deps.clone();
        self.items[index].fingerprint = new_fp.clone();
        self.items[index].name = new_name.clone();
        self.items[index].dirty = false;

        let newly_dirty = self.propagate_invalidation(
            index,
            slot_k,
            &old_name,
            &new_name,
            old_fp.as_ref(),
            new_fp.as_ref(),
        );
        let elapsed_ms = t0.elapsed().as_millis() as u64;
        (
            report,
            scope_preview,
            active_rewrites,
            elapsed_ms,
            newly_dirty,
        )
    }

    fn propagate_invalidation(
        &mut self,
        changed_idx: usize,
        slot_k: usize,
        old_name: &str,
        new_name: &str,
        old_fp: Option<&DefFingerprint>,
        new_fp: Option<&DefFingerprint>,
    ) -> Vec<usize> {
        let same_name = old_name == new_name;
        if same_name && old_fp.zip(new_fp).is_some_and(|(a, b)| a.body_eq(b)) {
            return Vec::new();
        }
        let body_only = same_name && old_fp.zip(new_fp).is_some_and(|(a, b)| a.interface_eq(b));

        let mut newly_dirty = Vec::new();
        for j in (changed_idx + 1)..self.items.len() {
            let meta = &mut self.items[j];
            let affected = if body_only {
                meta.deps.body_deps.contains(&slot_k)
            } else {
                meta.deps.type_deps.contains(&slot_k)
                    || meta.deps.body_deps.contains(&slot_k)
                    || meta
                        .deps
                        .ref_names
                        .iter()
                        .any(|n| n == old_name || n == new_name)
                    || meta.name == old_name
                    || meta.name == new_name
            };
            if affected && !meta.dirty {
                meta.dirty = true;
                newly_dirty.push(j);
            }
        }
        newly_dirty
    }
}

fn emit(evt_tx: &mpsc::Sender<WorkerEvent>, ctx: Option<&egui::Context>, evt: WorkerEvent) {
    let _ = evt_tx.send(evt);
    if let Some(c) = ctx {
        c.request_repaint();
    }
}

fn check_and_emit_append(
    state: &mut WorkerState,
    index: usize,
    src: &str,
    generation: u64,
    evt_tx: &mpsc::Sender<WorkerEvent>,
    ctx_ref: Option<&egui::Context>,
) {
    let (report, scope_preview, active_rewrites, elapsed_ms) = state.check_one_append(index, src);
    let def_slot = state.items.get(index).and_then(|m| m.def_slot);
    emit(
        evt_tx,
        ctx_ref,
        WorkerEvent::ItemResult {
            index,
            generation,
            def_slot,
            report,
            scope_preview,
            active_rewrites,
            elapsed_ms,
        },
    );
}

/// Process dirty items in `start..=end_inclusive` in place. If a `Rewrite` item
/// is dirty, falls back to prefix-rechecking `j..=end_inclusive` so active rewrite
/// tables stay exact for all following items.
fn process_dirty_range(
    state: &mut WorkerState,
    start: usize,
    end_inclusive: usize,
    sources: &[String],
    generation: u64,
    latest_gen: &AtomicU64,
    evt_tx: &mpsc::Sender<WorkerEvent>,
    ctx_ref: Option<&egui::Context>,
) {
    let mut j = start;
    while j <= end_inclusive && j < state.items.len() && j < sources.len() {
        if latest_gen.load(Ordering::Relaxed) != generation {
            return;
        }
        if !state.items[j].dirty {
            j += 1;
            continue;
        }
        if state.items[j].is_rewrite || state.items[j].def_slot.is_none() {
            // Rewrites alter global conversion for all subsequent items: recheck
            // the remaining prefix `j..=end_inclusive` linearly.
            state.truncate_to_item(j);
            for k in j..=end_inclusive.min(sources.len() - 1) {
                if latest_gen.load(Ordering::Relaxed) != generation {
                    return;
                }
                check_and_emit_append(state, k, &sources[k], generation, evt_tx, ctx_ref);
            }
            return;
        }

        let (report, scope_preview, active_rewrites, elapsed_ms, newly_dirty) =
            state.check_def_in_place(j, &sources[j]);
        let def_slot = state.items.get(j).and_then(|m| m.def_slot);
        emit(
            evt_tx,
            ctx_ref,
            WorkerEvent::ItemResult {
                index: j,
                generation,
                def_slot,
                report,
                scope_preview,
                active_rewrites,
                elapsed_ms,
            },
        );
        if !newly_dirty.is_empty() {
            emit(
                evt_tx,
                ctx_ref,
                WorkerEvent::MarkedStale {
                    indices: newly_dirty,
                    generation,
                },
            );
        }
        j += 1;
    }
}

fn can_edit_in_place(state: &WorkerState, index: usize, sources: &[String]) -> bool {
    if sources.len() != state.items.len() || index >= state.items.len() {
        return false;
    }
    if state.items[index].def_slot.is_none() || state.items[index].is_rewrite {
        return false;
    }
    // Prefix `[0..index)` must match and be clean so `slot_k` sees an up-to-date prefix.
    for i in 0..index {
        if state.checked_sources[i] != sources[i] || state.items[i].dirty {
            return false;
        }
    }
    // Stay in-place for `Def` or partial parse errors; fall back if converted to `Rewrite`.
    !matches!(parse_item(&sources[index]), Ok(SItem::Rewrite { .. }))
}

fn worker_loop(
    cmd_rx: mpsc::Receiver<WorkerCmd>,
    evt_tx: mpsc::Sender<WorkerEvent>,
    latest_gen: Arc<AtomicU64>,
    egui_ctx: Option<egui::Context>,
) {
    let mut state = WorkerState::new();
    let ctx_ref = egui_ctx.as_ref();

    while let Ok(cmd) = cmd_rx.recv() {
        match cmd {
            WorkerCmd::Shutdown => break,
            WorkerCmd::LoadAll {
                sources,
                generation,
            } => {
                if generation < latest_gen.load(Ordering::Relaxed) {
                    continue;
                }
                state.reset();
                for (i, src) in sources.iter().enumerate() {
                    if latest_gen.load(Ordering::Relaxed) != generation {
                        break;
                    }
                    check_and_emit_append(&mut state, i, src, generation, &evt_tx, ctx_ref);
                }
                if latest_gen.load(Ordering::Relaxed) == generation {
                    emit(&evt_tx, ctx_ref, WorkerEvent::BatchDone { generation });
                }
            }
            WorkerCmd::EditAt {
                index,
                sources,
                generation,
                check_downstream,
            } => {
                if generation < latest_gen.load(Ordering::Relaxed) || index >= sources.len() {
                    continue;
                }

                if can_edit_in_place(&state, index, &sources) {
                    let (report, scope_preview, active_rewrites, elapsed_ms, _newly_dirty) =
                        state.check_def_in_place(index, &sources[index]);
                    let def_slot = state.items.get(index).and_then(|m| m.def_slot);
                    emit(
                        &evt_tx,
                        ctx_ref,
                        WorkerEvent::ItemResult {
                            index,
                            generation,
                            def_slot,
                            report,
                            scope_preview,
                            active_rewrites,
                            elapsed_ms,
                        },
                    );
                    if latest_gen.load(Ordering::Relaxed) != generation {
                        continue;
                    }
                    let dirty_tail: Vec<usize> = ((index + 1)..state.items.len())
                        .filter(|&j| state.items[j].dirty)
                        .collect();
                    if !dirty_tail.is_empty() {
                        emit(
                            &evt_tx,
                            ctx_ref,
                            WorkerEvent::MarkedStale {
                                indices: dirty_tail,
                                generation,
                            },
                        );
                    }
                    if check_downstream && index + 1 < sources.len() {
                        process_dirty_range(
                            &mut state,
                            index + 1,
                            sources.len() - 1,
                            &sources,
                            generation,
                            &latest_gen,
                            &evt_tx,
                            ctx_ref,
                        );
                    }
                    if latest_gen.load(Ordering::Relaxed) == generation {
                        emit(&evt_tx, ctx_ref, WorkerEvent::BatchDone { generation });
                    }
                    continue;
                }

                // Fallback: full prefix rollback from first changed item.
                let mut first_diff = state
                    .checked_sources
                    .iter()
                    .zip(sources.iter())
                    .take(index)
                    .position(|(a, b)| a != b)
                    .unwrap_or_else(|| state.checked_sources.len().min(index));
                first_diff = first_diff.min(index);
                state.truncate_to_item(first_diff);

                for i in first_diff..=index {
                    if latest_gen.load(Ordering::Relaxed) != generation {
                        break;
                    }
                    check_and_emit_append(&mut state, i, &sources[i], generation, &evt_tx, ctx_ref);
                }
                if latest_gen.load(Ordering::Relaxed) != generation {
                    continue;
                }
                if index + 1 < sources.len() {
                    emit(
                        &evt_tx,
                        ctx_ref,
                        WorkerEvent::MarkedStale {
                            indices: ((index + 1)..sources.len()).collect(),
                            generation,
                        },
                    );
                }
                if check_downstream {
                    for i in (index + 1)..sources.len() {
                        if latest_gen.load(Ordering::Relaxed) != generation {
                            break;
                        }
                        check_and_emit_append(
                            &mut state,
                            i,
                            &sources[i],
                            generation,
                            &evt_tx,
                            ctx_ref,
                        );
                    }
                }
                if latest_gen.load(Ordering::Relaxed) == generation {
                    emit(&evt_tx, ctx_ref, WorkerEvent::BatchDone { generation });
                }
            }
            WorkerCmd::CheckUpTo {
                end_inclusive,
                sources,
                generation,
            } => {
                if generation < latest_gen.load(Ordering::Relaxed) || sources.is_empty() {
                    continue;
                }
                let end = end_inclusive.min(sources.len() - 1);
                let matching_prefix = state.items.len() == sources.len()
                    && (0..=end).all(|i| state.checked_sources[i] == sources[i]);

                if matching_prefix {
                    process_dirty_range(
                        &mut state,
                        0,
                        end,
                        &sources,
                        generation,
                        &latest_gen,
                        &evt_tx,
                        ctx_ref,
                    );
                } else {
                    let first_diff = state
                        .checked_sources
                        .iter()
                        .zip(sources.iter())
                        .take(end + 1)
                        .position(|(a, b)| a != b)
                        .unwrap_or_else(|| state.checked_sources.len().min(end + 1));

                    state.truncate_to_item(first_diff);
                    for i in first_diff..=end {
                        if latest_gen.load(Ordering::Relaxed) != generation {
                            break;
                        }
                        check_and_emit_append(
                            &mut state,
                            i,
                            &sources[i],
                            generation,
                            &evt_tx,
                            ctx_ref,
                        );
                    }
                }
                if latest_gen.load(Ordering::Relaxed) == generation {
                    emit(&evt_tx, ctx_ref, WorkerEvent::BatchDone { generation });
                }
            }
            WorkerCmd::RunScratchpad {
                at_index,
                hole_index,
                sources,
                query,
                request_id,
            } => {
                let t0 = Instant::now();
                let target_prefix = if hole_index.is_some() {
                    at_index.min(sources.len())
                } else {
                    (at_index + 1).min(sources.len())
                };

                let first_diff = state
                    .checked_sources
                    .iter()
                    .zip(sources.iter())
                    .take(target_prefix)
                    .position(|(a, b)| a != b)
                    .unwrap_or_else(|| state.checked_sources.len().min(target_prefix));
                if first_diff < state.checkpoints.len() && first_diff < target_prefix {
                    state.truncate_to_item(first_diff);
                }
                if target_prefix > 0 && state.items.len() == sources.len() {
                    let gen_dummy = latest_gen.load(Ordering::Relaxed);
                    process_dirty_range(
                        &mut state,
                        0,
                        target_prefix - 1,
                        &sources,
                        gen_dummy,
                        &latest_gen,
                        &evt_tx,
                        ctx_ref,
                    );
                }
                for i in state.checkpoints.len()..target_prefix {
                    let _ = state.check_one_append(i, &sources[i]);
                }

                let mut scratch_checker = state.checker.clone();
                if target_prefix < state.items.len() {
                    let defs_len = state.items[target_prefix].defs_before;
                    let rules = state.items[target_prefix].rules_before.clone();
                    scratch_checker.truncate_to(ItemCheckpoint {
                        defs_len,
                        rewrites_len: 0,
                        rules_len: rules.len(),
                        ucons_len: 0,
                    });
                    scratch_checker.set_rewrite_table(rules);
                }

                let output = if let Some(h_idx) = hole_index {
                    match sources.get(at_index) {
                        Some(src) => match parse_item(src) {
                            Ok(item) => scratch_checker.eval_scratchpad_in_item_hole(
                                item,
                                src,
                                h_idx,
                                &query,
                            ),
                            Err(pe) => Err(format!("active item parse error: {}", pe.msg)),
                        },
                        None => Err("invalid active item index".to_string()),
                    }
                } else {
                    scratch_checker.eval_scratchpad(&query)
                };
                let elapsed_ms = t0.elapsed().as_millis() as u64;
                emit(
                    &evt_tx,
                    ctx_ref,
                    WorkerEvent::ScratchpadResult {
                        request_id,
                        output,
                        elapsed_ms,
                    },
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::document::ProjectDoc;
    use std::time::Duration;

    fn collect_until_done(handle: &WorkerHandle, gen: u64) -> Vec<WorkerEvent> {
        let mut events = Vec::new();
        let deadline = Instant::now() + Duration::from_secs(30);
        while Instant::now() < deadline {
            if let Some(ev) = handle.try_recv() {
                let done = matches!(ev, WorkerEvent::BatchDone { generation } if generation == gen);
                events.push(ev);
                if done {
                    break;
                }
            } else {
                std::thread::sleep(Duration::from_millis(5));
            }
        }
        events
    }

    #[test]
    fn worker_load_edit_stale_and_scratchpad() {
        let doc = ProjectDoc::from_source(None, include_str!("../../../examples/holes.sig"));
        let mut sources = doc.sources();
        assert!(sources.len() >= 3);

        let handle = WorkerHandle::spawn(None);
        let g1 = handle.next_generation();
        handle.send(WorkerCmd::LoadAll {
            sources: sources.clone(),
            generation: g1,
        });
        let evs1 = collect_until_done(&handle, g1);
        let results1: Vec<_> = evs1
            .iter()
            .filter_map(|e| match e {
                WorkerEvent::ItemResult { index, report, .. } => Some((*index, report)),
                _ => None,
            })
            .collect();
        assert_eq!(results1.len(), sources.len());
        assert!(results1
            .iter()
            .all(|(_, r)| matches!(r.status, ItemStatus::Ok { .. })));

        // Edit item 0 changing its type/name or body: since `u` had `def u : Unit = _;`,
        // changing it to `def u : Unit = ();` keeps identical canonical body & interface -> 0 stale!
        sources[0] = "def u : Unit = ();".to_string();
        let g2 = handle.next_generation();
        handle.send(WorkerCmd::EditAt {
            index: 0,
            sources: sources.clone(),
            generation: g2,
            check_downstream: false,
        });
        let evs2 = collect_until_done(&handle, g2);
        assert!(!evs2.iter().any(|e| matches!(
            e,
            WorkerEvent::MarkedStale { generation, .. } if *generation == g2
        )));

        // Scratchpad query after item 0
        handle.send(WorkerCmd::RunScratchpad {
            at_index: 0,
            hole_index: None,
            sources: sources.clone(),
            query: ScratchpadQuery::TypeOf("u".to_string()),
            request_id: 42,
        });
        let deadline = Instant::now() + Duration::from_secs(5);
        let mut got_scratch = None;
        while Instant::now() < deadline {
            if let Some(WorkerEvent::ScratchpadResult {
                request_id: 42,
                output,
                ..
            }) = handle.try_recv()
            {
                got_scratch = Some(output);
                break;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        let scratch = got_scratch.expect("scratchpad result").expect("ok");
        assert_eq!(scratch.ty.as_deref(), Some("Unit"));
    }

    #[test]
    fn worker_preempts_stale_generation() {
        let doc = ProjectDoc::from_source(None, include_str!("../../../examples/nat.sig"));
        let sources = doc.sources();
        let handle = WorkerHandle::spawn(None);

        let g_old = handle.next_generation();
        let g_new = handle.next_generation();
        handle.send(WorkerCmd::LoadAll {
            sources: sources.clone(),
            generation: g_old,
        });
        handle.send(WorkerCmd::LoadAll {
            sources,
            generation: g_new,
        });

        let evs = collect_until_done(&handle, g_new);
        assert!(!evs.iter().any(|e| matches!(
            e,
            WorkerEvent::ItemResult { generation, .. } if *generation == g_old
        )));
    }

    #[test]
    fn worker_body_edit_skips_unrelated_and_non_unfolding_defs() {
        let src = "\
            def Bool : * = Unit or Unit;\n\
            def btrue : Bool = inl ();\n\
            def bfalse : Bool = inr ();\n\
            def f : Bool -> Bool = \\x. btrue;\n\
            def unrelated : * = Unit;\n\
            def type_only_user : Bool -> Bool = \\x. f x;\n\
            def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> (P a) -> (P b);\n\
            def id_path : (T:*) -> (v:T) -> path T v v = \\T v P x. x;\n\
            def body_unfolder : path Bool (f bfalse) btrue = id_path Bool btrue;\n";
        let doc = ProjectDoc::from_source(None, src);
        let mut sources = doc.sources();
        assert_eq!(sources.len(), 9);

        let handle = WorkerHandle::spawn(None);
        let g1 = handle.next_generation();
        handle.send(WorkerCmd::LoadAll {
            sources: sources.clone(),
            generation: g1,
        });
        let evs1 = collect_until_done(&handle, g1);
        assert_eq!(
            evs1.iter()
                .filter(|e| matches!(e, WorkerEvent::ItemResult { .. }))
                .count(),
            9
        );

        // Edit `f` (index 3) body only: interface `Bool -> Bool` stays identical.
        // Only `body_unfolder` (index 8) unfolded `f`! `unrelated` (4) and
        // `type_only_user` (5) must NOT be marked stale or rechecked.
        sources[3] = "def f : Bool -> Bool = \\x. bfalse;".to_string();
        let g2 = handle.next_generation();
        handle.send(WorkerCmd::EditAt {
            index: 3,
            sources: sources.clone(),
            generation: g2,
            check_downstream: true,
        });
        let evs2 = collect_until_done(&handle, g2);

        let stale_indices: Vec<usize> = evs2
            .iter()
            .filter_map(|e| match e {
                WorkerEvent::MarkedStale { indices, .. } => Some(indices.clone()),
                _ => None,
            })
            .flatten()
            .collect();
        assert_eq!(stale_indices, vec![8]);

        let rechecked: Vec<(usize, bool)> = evs2
            .iter()
            .filter_map(|e| match e {
                WorkerEvent::ItemResult { index, report, .. } => {
                    Some((*index, matches!(report.status, ItemStatus::Ok { .. })))
                }
                _ => None,
            })
            .collect();
        assert_eq!(rechecked, vec![(3, true), (8, false)]);
    }

    #[test]
    fn worker_nat_sig_body_edit_skips_unrelated_section() {
        let doc = ProjectDoc::from_source(None, include_str!("../../../examples/nat.sig"));
        let mut sources = doc.sources();
        let wone_idx = doc
            .items
            .iter()
            .position(|it| it.cached_name == "wone")
            .expect("wone in nat.sig");
        let copy_beta_idx = doc
            .items
            .iter()
            .position(|it| it.cached_name == "copyBeta")
            .expect("copyBeta in nat.sig");
        let nat_ind_idx = doc
            .items
            .iter()
            .position(|it| it.cached_name == "nat_ind")
            .expect("nat_ind in nat.sig");
        let church_nat_idx = doc
            .items
            .iter()
            .position(|it| it.cached_name == "Nat")
            .expect("Nat in nat.sig");
        assert!(wone_idx < copy_beta_idx && copy_beta_idx < nat_ind_idx && nat_ind_idx < church_nat_idx);

        let handle = WorkerHandle::spawn(None);
        let g1 = handle.next_generation();
        handle.send(WorkerCmd::LoadAll {
            sources: sources.clone(),
            generation: g1,
        });
        let _ = collect_until_done(&handle, g1);

        // Edit `wone`'s body (keeping its type `WNat`), and check downstream.
        sources[wone_idx] = "def wone : WNat = wzero;".to_string();

        let g2 = handle.next_generation();
        handle.send(WorkerCmd::EditAt {
            index: wone_idx,
            sources: sources.clone(),
            generation: g2,
            check_downstream: true,
        });
        let evs2 = collect_until_done(&handle, g2);

        let rechecked_indices: Vec<usize> = evs2
            .iter()
            .filter_map(|e| match e {
                WorkerEvent::ItemResult { index, .. } => Some(*index),
                _ => None,
            })
            .collect();
        // `copyBeta` unfolds `wone`, so it must be rechecked.
        assert!(rechecked_indices.contains(&copy_beta_idx));
        // `nat_ind` and Church `Nat` do not depend on `wone` and must be skipped!
        assert!(!rechecked_indices.contains(&nat_ind_idx));
        assert!(!rechecked_indices.contains(&church_nat_idx));
        assert!(rechecked_indices.len() < sources.len() - wone_idx);
    }
}
