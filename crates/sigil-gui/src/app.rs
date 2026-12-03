use std::collections::{HashMap, HashSet};
use std::path::PathBuf;
use std::time::{Duration, Instant};

use eframe::egui::{self, Color32, FontData, FontDefinitions, FontFamily, Key, Modifiers, RichText, Stroke};
use sigil_neo::check::{ItemCheckReport, ItemStatus, ScratchpadOutput, ScratchpadQuery};
use sigil_neo::lexer::{line_col, Span};

use crate::dep_map::{DepEdgeKind, DepMapAction, DepMapState, NodeSnapshot, NodeStatus};
use crate::document::{ItemKind, ProjectDoc};
use crate::highlight::highlight_sigil;
use crate::worker::{WorkerCmd, WorkerEvent, WorkerHandle};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CenterView {
    Editor,
    DepMap,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OutlineFilter {
    All,
    Issues,
    Stale,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum InspectorTab {
    Holes,
    Scope,
    Deps,
    Scratchpad,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ScratchMode {
    TypeOf,
    Norm,
    Whnf,
    Conv,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StatusBadgeKind {
    Ok,
    Holes(usize),
    Poisoned,
    Failed,
    Stale,
}

#[derive(Debug, Clone)]
enum ItemRuntimeState {
    Unchecked,
    Stale {
        previous: Option<ItemCheckReport>,
        def_slot: Option<usize>,
    },
    Checked {
        report: ItemCheckReport,
        def_slot: Option<usize>,
        scope_preview: Vec<(String, Option<String>, bool)>,
        active_rewrites: Vec<String>,
        elapsed_ms: u64,
    },
}

impl ItemRuntimeState {
    fn report(&self) -> Option<&ItemCheckReport> {
        match self {
            ItemRuntimeState::Checked { report, .. } => Some(report),
            ItemRuntimeState::Stale { previous, .. } => previous.as_ref(),
            ItemRuntimeState::Unchecked => None,
        }
    }

    fn def_slot(&self) -> Option<usize> {
        match self {
            ItemRuntimeState::Checked { def_slot, .. }
            | ItemRuntimeState::Stale { def_slot, .. } => *def_slot,
            ItemRuntimeState::Unchecked => None,
        }
    }

    fn node_status(&self) -> NodeStatus {
        match self.badge_kind() {
            StatusBadgeKind::Ok => NodeStatus::Ok,
            StatusBadgeKind::Holes(n) => NodeStatus::Holes(n),
            StatusBadgeKind::Poisoned => NodeStatus::Poisoned,
            StatusBadgeKind::Failed => NodeStatus::Failed,
            StatusBadgeKind::Stale => NodeStatus::Stale,
        }
    }

    fn is_stale(&self) -> bool {
        matches!(self, ItemRuntimeState::Stale { .. } | ItemRuntimeState::Unchecked)
    }

    fn badge_kind(&self) -> StatusBadgeKind {
        match self {
            ItemRuntimeState::Unchecked | ItemRuntimeState::Stale { .. } => StatusBadgeKind::Stale,
            ItemRuntimeState::Checked { report, .. } => match &report.status {
                ItemStatus::Ok { .. } => StatusBadgeKind::Ok,
                ItemStatus::HasHoles { holes, .. } => StatusBadgeKind::Holes(holes.len()),
                ItemStatus::Failed { error, .. } => {
                    if error.contains("reference to failed definition") {
                        StatusBadgeKind::Poisoned
                    } else {
                        StatusBadgeKind::Failed
                    }
                }
            },
        }
    }
}

#[derive(Debug, Clone)]
struct ScratchHistoryEntry {
    query_label: String,
    scope_label: String,
    result: Result<ScratchpadOutput, String>,
    elapsed_ms: u64,
}

pub struct SigilApp {
    doc: ProjectDoc,
    states: Vec<ItemRuntimeState>,
    active_index: usize,

    worker: WorkerHandle,
    current_gen: u64,
    checking_active: bool,
    has_unicode_math_font: bool,

    // Debounced live checking
    pending_edit_index: Option<usize>,
    pending_edit_at: Option<Instant>,
    pending_downstream_needed: bool,
    pending_downstream_at: Option<Instant>,
    auto_check_downstream: bool,

    // Outline UI state
    outline_search: String,
    outline_filter: OutlineFilter,
    collapsed_sections: HashSet<String>,
    section_editor_open: bool,
    section_draft: String,

    // Editor & center pane UI state
    center_view: CenterView,
    pending_cursor_jump: Option<Span>,
    show_raw_modal: bool,
    graph_version: u64,
    dep_map: DepMapState,

    // Inspector UI state
    inspector_tab: InspectorTab,
    user_pinned_tab_for_item: Option<usize>,
    show_normalized_types: bool,
    hole_fill_drafts: HashMap<u32, String>,
    scope_search: String,
    expanded_scope_names: HashSet<String>,

    // Scratchpad UI state
    scratch_mode: ScratchMode,
    scratch_input: String,
    scratch_rhs: String,
    scratch_hole_index: Option<usize>,
    scratch_next_req_id: u64,
    scratch_pending: HashMap<u64, (String, String)>,
    scratch_history: Vec<ScratchHistoryEntry>,
}

impl SigilApp {
    pub fn new(cc: &eframe::CreationContext<'_>, initial_path: Option<PathBuf>) -> Self {
        let has_unicode_math_font = install_unicode_fallback_fonts(&cc.egui_ctx);

        let doc = if let Some(path) = initial_path {
            match std::fs::read_to_string(&path) {
                Ok(src) => ProjectDoc::from_source(Some(path), &src),
                Err(_) => ProjectDoc::empty(),
            }
        } else {
            ProjectDoc::empty()
        };

        let worker = WorkerHandle::spawn(Some(cc.egui_ctx.clone()));
        let mut app = Self {
            states: vec![ItemRuntimeState::Unchecked; doc.items.len()],
            doc,
            active_index: 0,
            worker,
            current_gen: 0,
            checking_active: false,
            has_unicode_math_font,
            pending_edit_index: None,
            pending_edit_at: None,
            pending_downstream_needed: false,
            pending_downstream_at: None,
            auto_check_downstream: true,
            outline_search: String::new(),
            outline_filter: OutlineFilter::All,
            collapsed_sections: HashSet::new(),
            section_editor_open: false,
            section_draft: String::new(),
            center_view: CenterView::Editor,
            pending_cursor_jump: None,
            show_raw_modal: false,
            graph_version: 1,
            dep_map: DepMapState::default(),
            inspector_tab: InspectorTab::Holes,
            user_pinned_tab_for_item: None,
            show_normalized_types: false,
            hole_fill_drafts: HashMap::new(),
            scope_search: String::new(),
            expanded_scope_names: HashSet::new(),
            scratch_mode: ScratchMode::TypeOf,
            scratch_input: String::new(),
            scratch_rhs: String::new(),
            scratch_hole_index: None,
            scratch_next_req_id: 1,
            scratch_pending: HashMap::new(),
            scratch_history: Vec::new(),
        };
        app.dispatch_load_all();
        app
    }

    fn sync_states_len(&mut self) {
        self.states
            .resize(self.doc.items.len(), ItemRuntimeState::Unchecked);
    }

    fn dispatch_load_all(&mut self) {
        self.sync_states_len();
        self.states.fill(ItemRuntimeState::Unchecked);
        self.graph_version = self.graph_version.wrapping_add(1);
        self.dep_map.focus_on(self.active_index);
        let generation = self.worker.next_generation();
        self.current_gen = generation;
        self.checking_active = true;
        self.pending_edit_index = None;
        self.pending_edit_at = None;
        self.pending_downstream_needed = false;
        self.pending_downstream_at = None;
        self.worker.send(WorkerCmd::LoadAll {
            sources: self.doc.sources(),
            generation,
        });
    }

    fn dispatch_edit_at(&mut self, index: usize, check_downstream: bool) {
        self.sync_states_len();
        if index >= self.doc.items.len() {
            return;
        }
        let generation = self.worker.next_generation();
        self.current_gen = generation;
        self.checking_active = true;
        self.pending_downstream_at = None;
        self.pending_downstream_needed = !check_downstream && self.auto_check_downstream;
        self.worker.send(WorkerCmd::EditAt {
            index,
            sources: self.doc.sources(),
            generation,
            check_downstream,
        });
    }

    fn dispatch_check_up_to(&mut self, end_inclusive: usize) {
        if self.doc.items.is_empty() {
            return;
        }
        let end = end_inclusive.min(self.doc.items.len() - 1);
        let generation = self.worker.next_generation();
        self.current_gen = generation;
        self.checking_active = true;
        self.pending_downstream_needed = false;
        self.pending_downstream_at = None;
        self.worker.send(WorkerCmd::CheckUpTo {
            end_inclusive: end,
            sources: self.doc.sources(),
            generation,
        });
    }

    fn mark_stale_from(&mut self, from_index: usize) {
        let mut changed = false;
        for state in self.states.iter_mut().skip(from_index) {
            match state {
                ItemRuntimeState::Checked {
                    report, def_slot, ..
                } => {
                    *state = ItemRuntimeState::Stale {
                        previous: Some(report.clone()),
                        def_slot: *def_slot,
                    };
                    changed = true;
                }
                ItemRuntimeState::Stale { .. } | ItemRuntimeState::Unchecked => {}
            }
        }
        if changed {
            self.graph_version = self.graph_version.wrapping_add(1);
        }
    }

    fn mark_stale_indices(&mut self, indices: &[usize]) {
        let mut changed = false;
        for &idx in indices {
            if let Some(state) = self.states.get_mut(idx) {
                match state {
                    ItemRuntimeState::Checked {
                        report, def_slot, ..
                    } => {
                        *state = ItemRuntimeState::Stale {
                            previous: Some(report.clone()),
                            def_slot: *def_slot,
                        };
                        changed = true;
                    }
                    ItemRuntimeState::Stale { .. } | ItemRuntimeState::Unchecked => {}
                }
            }
        }
        if changed {
            self.graph_version = self.graph_version.wrapping_add(1);
        }
    }

    fn ensure_dep_graph(&mut self) {
        let show_norm = self.show_normalized_types;
        let snapshots: Vec<NodeSnapshot<'_>> = self
            .states
            .iter()
            .map(|st| {
                let rep = st.report();
                let elaborated_ty = rep.and_then(|r| match &r.status {
                    ItemStatus::Ok {
                        elaborated_ty,
                        elaborated_ty_norm,
                        ..
                    } => {
                        if show_norm {
                            elaborated_ty_norm.clone().or_else(|| elaborated_ty.clone())
                        } else {
                            elaborated_ty.clone()
                        }
                    }
                    _ => None,
                });
                NodeSnapshot {
                    report: rep,
                    def_slot: st.def_slot(),
                    status: st.node_status(),
                    elaborated_ty,
                }
            })
            .collect();
        self.dep_map
            .sync_graph(&self.doc, &snapshots, self.graph_version);
    }

    fn auto_pick_inspector_tab(&mut self, idx: usize) {
        if self.user_pinned_tab_for_item == Some(idx) {
            return;
        }
        if let Some(ItemRuntimeState::Checked { report, .. }) = self.states.get(idx) {
            let show_holes = match &report.status {
                ItemStatus::HasHoles { .. } => true,
                ItemStatus::Ok { solved_holes, .. } => !solved_holes.is_empty(),
                ItemStatus::Failed { .. } => false,
            };
            self.inspector_tab = if show_holes {
                InspectorTab::Holes
            } else {
                InspectorTab::Scope
            };
        }
    }

    fn poll_worker(&mut self) {
        while let Some(ev) = self.worker.try_recv() {
            match ev {
                WorkerEvent::ItemResult {
                    index,
                    generation,
                    def_slot,
                    report,
                    scope_preview,
                    active_rewrites,
                    elapsed_ms,
                } => {
                    if generation != self.current_gen {
                        continue;
                    }
                    if index < self.states.len() {
                        self.states[index] = ItemRuntimeState::Checked {
                            report,
                            def_slot,
                            scope_preview,
                            active_rewrites,
                            elapsed_ms,
                        };
                        self.graph_version = self.graph_version.wrapping_add(1);
                        if index == self.active_index {
                            self.auto_pick_inspector_tab(index);
                        }
                    }
                }
                WorkerEvent::MarkedStale {
                    indices,
                    generation,
                } => {
                    if generation != self.current_gen {
                        continue;
                    }
                    self.mark_stale_indices(&indices);
                }
                WorkerEvent::BatchDone { generation } => {
                    if generation == self.current_gen {
                        self.checking_active = false;
                        if self.pending_downstream_needed && self.auto_check_downstream {
                            self.pending_downstream_needed = false;
                            self.pending_downstream_at =
                                Some(Instant::now() + Duration::from_millis(350));
                        }
                    }
                }
                WorkerEvent::ScratchpadResult {
                    request_id,
                    output,
                    elapsed_ms,
                } => {
                    if let Some((query_label, scope_label)) =
                        self.scratch_pending.remove(&request_id)
                    {
                        self.scratch_history.insert(
                            0,
                            ScratchHistoryEntry {
                                query_label,
                                scope_label,
                                result: output,
                                elapsed_ms,
                            },
                        );
                        if self.scratch_history.len() > 20 {
                            self.scratch_history.truncate(20);
                        }
                    }
                }
            }
        }
    }

    fn process_debounced_checks(&mut self, ctx: &egui::Context) {
        let now = Instant::now();
        if let (Some(idx), Some(at)) = (self.pending_edit_index, self.pending_edit_at) {
            if now >= at {
                self.pending_edit_index = None;
                self.pending_edit_at = None;
                self.dispatch_edit_at(idx, false);
            } else {
                ctx.request_repaint_after(at.saturating_duration_since(now));
            }
        }

        if let Some(ds_at) = self.pending_downstream_at {
            if self.pending_edit_at.is_none() && !self.checking_active && self.auto_check_downstream
            {
                if now >= ds_at {
                    self.pending_downstream_at = None;
                    if !self.doc.items.is_empty() {
                        self.dispatch_check_up_to(self.doc.items.len() - 1);
                    }
                } else {
                    ctx.request_repaint_after(ds_at.saturating_duration_since(now));
                }
            }
        }
    }

    fn select_item(&mut self, idx: usize) {
        if idx >= self.doc.items.len() {
            return;
        }

        // Flush any pending edit debounce before switching items so a stale timer
        // never overwrites or marks the new item stale afterward.
        let flushed_prev = if let Some(prev) = self.pending_edit_index.take() {
            self.pending_edit_at = None;
            if prev < idx {
                self.dispatch_check_up_to(idx);
                true
            } else {
                self.dispatch_edit_at(prev, false);
                false
            }
        } else {
            false
        };

        self.active_index = idx;
        self.user_pinned_tab_for_item = None;
        self.scratch_hole_index = None;
        self.section_editor_open = false;
        self.dep_map.focus_on(idx);

        if !flushed_prev {
            if self.states.get(idx).is_some_and(|s| s.is_stale()) {
                self.dispatch_check_up_to(idx);
            } else {
                self.auto_pick_inspector_tab(idx);
            }
        }
    }

    fn open_file_dialog(&mut self) {
        if let Some(path) = rfd::FileDialog::new()
            .add_filter("Sigil files", &["sig"])
            .pick_file()
        {
            if let Ok(src) = std::fs::read_to_string(&path) {
                self.doc = ProjectDoc::from_source(Some(path), &src);
                self.active_index = 0;
                self.user_pinned_tab_for_item = None;
                self.hole_fill_drafts.clear();
                self.scratch_hole_index = None;
                self.dispatch_load_all();
            }
        }
    }

    fn save_file(&mut self, save_as: bool) {
        let target_path = if !save_as {
            self.doc.path.clone()
        } else {
            None
        }
        .or_else(|| {
            rfd::FileDialog::new()
                .add_filter("Sigil files", &["sig"])
                .set_file_name("project.sig")
                .save_file()
        });

        if let Some(path) = target_path {
            let content = self.doc.to_source();
            if std::fs::write(&path, content).is_ok() {
                self.doc.path = Some(path);
                self.doc.dirty = false;
            }
        }
    }

    fn replace_hole_span(&mut self, idx: usize, span: Span, replacement: &str, wrap_parens: bool) {
        let Some(it) = self.doc.items.get(idx) else {
            return;
        };
        let mut s = it.source.clone();
        if span.start <= span.end
            && span.end <= s.len()
            && s.is_char_boundary(span.start)
            && s.is_char_boundary(span.end)
            && &s[span.start..span.end] == "_"
        {
            let trimmed = replacement.trim();
            let final_repl = if wrap_parens
                && trimmed.contains(' ')
                && !(trimmed.starts_with('(') && trimmed.ends_with(')'))
            {
                format!("({trimmed})")
            } else {
                trimmed.to_string()
            };
            s.replace_range(span.start..span.end, &final_repl);
            self.doc.update_source(idx, s);
            self.pending_edit_index = None;
            self.pending_edit_at = None;
            self.dispatch_edit_at(idx, self.auto_check_downstream);
        }
    }

    fn trigger_scratchpad(&mut self) {
        let (query, label) = match self.scratch_mode {
            ScratchMode::TypeOf => (
                ScratchpadQuery::TypeOf(self.scratch_input.clone()),
                format!(":type {}", self.scratch_input.trim()),
            ),
            ScratchMode::Norm => (
                ScratchpadQuery::Norm(self.scratch_input.clone()),
                format!(":norm {}", self.scratch_input.trim()),
            ),
            ScratchMode::Whnf => (
                ScratchpadQuery::Whnf(self.scratch_input.clone()),
                format!(":whnf {}", self.scratch_input.trim()),
            ),
            ScratchMode::Conv => (
                ScratchpadQuery::Conv {
                    lhs: self.scratch_input.clone(),
                    rhs: self.scratch_rhs.clone(),
                },
                format!(
                    ":conv {} == {}",
                    self.scratch_input.trim(),
                    self.scratch_rhs.trim()
                ),
            ),
        };
        let scope_label = match self.scratch_hole_index {
            Some(h) => format!(
                "{} (Hole #{})",
                self.doc
                    .items
                    .get(self.active_index)
                    .map(|i| i.cached_name.as_str())
                    .unwrap_or("?"),
                h + 1
            ),
            None => format!(
                "after #{} ({})",
                self.active_index + 1,
                self.doc
                    .items
                    .get(self.active_index)
                    .map(|i| i.cached_name.as_str())
                    .unwrap_or("?")
            ),
        };
        let req_id = self.scratch_next_req_id;
        self.scratch_next_req_id += 1;
        self.scratch_pending.insert(req_id, (label, scope_label));
        self.worker.send(WorkerCmd::RunScratchpad {
            at_index: self.active_index,
            hole_index: self.scratch_hole_index,
            sources: self.doc.sources(),
            query,
            request_id: req_id,
        });
    }

    fn summary_counts(&self) -> (usize, usize, usize, usize) {
        let mut ok = 0;
        let mut holes = 0;
        let mut err = 0;
        let mut stale = 0;
        for st in &self.states {
            match st {
                ItemRuntimeState::Unchecked | ItemRuntimeState::Stale { .. } => stale += 1,
                ItemRuntimeState::Checked { report, .. } => match &report.status {
                    ItemStatus::Ok { .. } => ok += 1,
                    ItemStatus::HasHoles { holes: hs, .. } => holes += hs.len(),
                    ItemStatus::Failed { .. } => err += 1,
                },
            }
        }
        (ok, holes, err, stale)
    }

    fn render_top_bar(&mut self, ctx: &egui::Context) {
        egui::TopBottomPanel::top("top_bar").show(ctx, |ui| {
            ui.horizontal_wrapped(|ui| {
                if ui.button("New").clicked() {
                    self.doc = ProjectDoc::empty();
                    self.active_index = 0;
                    self.user_pinned_tab_for_item = None;
                    self.hole_fill_drafts.clear();
                    self.scratch_hole_index = None;
                    self.dispatch_load_all();
                }
                if ui.button("Open").clicked() {
                    self.open_file_dialog();
                }
                if ui.button("Save").clicked() {
                    self.save_file(false);
                }
                if ui.button("Save As").clicked() {
                    self.save_file(true);
                }

                ui.separator();
                let title = self
                    .doc
                    .path
                    .as_ref()
                    .and_then(|p| p.file_name())
                    .map(|s| s.to_string_lossy().to_string())
                    .unwrap_or_else(|| "untitled.sig".to_string());
                let dirty_mark = if self.doc.dirty { "*" } else { "" };
                ui.label(RichText::new(format!("{title}{dirty_mark}")).strong());

                ui.separator();
                let (ok, holes, err, stale) = self.summary_counts();
                paint_dot(ui, Color32::from_rgb(80, 195, 115), true);
                ui.colored_label(Color32::from_rgb(80, 195, 115), format!("{ok} ok"));
                paint_dot(ui, Color32::from_rgb(235, 180, 64), true);
                ui.colored_label(Color32::from_rgb(235, 180, 64), format!("{holes} holes"));
                paint_dot(ui, Color32::from_rgb(235, 92, 92), true);
                ui.colored_label(Color32::from_rgb(235, 92, 92), format!("{err} err"));
                if stale > 0 {
                    paint_dot(ui, Color32::GRAY, false);
                    ui.colored_label(Color32::GRAY, format!("{stale} stale"));
                }
                if self.checking_active {
                    ui.spinner();
                }

                ui.with_layout(egui::Layout::right_to_left(egui::Align::Center), |ui| {
                    ui.toggle_value(&mut self.show_raw_modal, "Raw .sig");
                    ui.checkbox(&mut self.auto_check_downstream, "Auto-check downstream");
                    if ui.button("Check Rest").clicked() && !self.doc.items.is_empty() {
                        self.pending_edit_index = None;
                        self.pending_edit_at = None;
                        self.dispatch_check_up_to(self.doc.items.len() - 1);
                    }
                    ui.separator();
                    if ui
                        .selectable_label(self.center_view == CenterView::DepMap, "Dep Map")
                        .clicked()
                    {
                        if self.center_view != CenterView::DepMap {
                            self.center_view = CenterView::DepMap;
                            self.dep_map.focus_on(self.active_index);
                        }
                    }
                    if ui
                        .selectable_label(self.center_view == CenterView::Editor, "Editor")
                        .clicked()
                    {
                        self.center_view = CenterView::Editor;
                    }
                });
            });
        });
    }

    fn render_outline(&mut self, ctx: &egui::Context) {
        egui::SidePanel::left("project_outline")
            .default_width(250.0)
            .min_width(205.0)
            .show(ctx, |ui| {
                ui.heading("Outline");
                ui.add(
                    egui::TextEdit::singleline(&mut self.outline_search)
                        .hint_text("Search definitions...")
                        .desired_width(f32::INFINITY),
                );
                ui.horizontal(|ui| {
                    ui.selectable_value(&mut self.outline_filter, OutlineFilter::All, "All");
                    ui.selectable_value(&mut self.outline_filter, OutlineFilter::Issues, "Issues");
                    ui.selectable_value(&mut self.outline_filter, OutlineFilter::Stale, "Stale");
                });
                ui.separator();

                let footer_h = if self.section_editor_open { 86.0 } else { 58.0 };
                let scroll_h = (ui.available_height() - footer_h).max(80.0);

                let search_lower = self.outline_search.to_lowercase();
                let mut current_section: Option<String> = None;
                let mut jump_to: Option<usize> = None;

                egui::ScrollArea::vertical()
                    .id_salt("outline_scroll")
                    .auto_shrink([false, false])
                    .max_height(scroll_h)
                    .show(ui, |ui| {
                        for idx in 0..self.doc.items.len() {
                            let item = &self.doc.items[idx];
                            if let Some(ref sec) = item.section {
                                current_section = Some(sec.clone());
                                let is_collapsed = self.collapsed_sections.contains(sec);
                                let arrow = if is_collapsed { ">" } else { "v" };
                                if ui
                                    .selectable_label(
                                        false,
                                        RichText::new(format!("{arrow} {sec}"))
                                            .small()
                                            .strong()
                                            .color(Color32::from_rgb(150, 175, 220)),
                                    )
                                    .clicked()
                                {
                                    if is_collapsed {
                                        self.collapsed_sections.remove(sec);
                                    } else {
                                        self.collapsed_sections.insert(sec.clone());
                                    }
                                }
                            }

                            if let Some(ref sec) = current_section {
                                if self.collapsed_sections.contains(sec)
                                    && idx != self.active_index
                                {
                                    continue;
                                }
                            }

                            if !search_lower.is_empty()
                                && !item.cached_name.to_lowercase().contains(&search_lower)
                            {
                                continue;
                            }

                            let state = self
                                .states
                                .get(idx)
                                .cloned()
                                .unwrap_or(ItemRuntimeState::Unchecked);
                            let badge = state.badge_kind();
                            let is_issue = matches!(
                                badge,
                                StatusBadgeKind::Holes(_)
                                    | StatusBadgeKind::Poisoned
                                    | StatusBadgeKind::Failed
                            );

                            match self.outline_filter {
                                OutlineFilter::All => {}
                                OutlineFilter::Issues if !is_issue => continue,
                                OutlineFilter::Stale if !state.is_stale() => continue,
                                _ => {}
                            }

                            let selected = idx == self.active_index;
                            let kind_tag = match item.kind {
                                ItemKind::Def => "def",
                                ItemKind::Rewrite => "rw ",
                            };

                            ui.horizontal(|ui| {
                                render_outline_badge(ui, badge);
                                let mut name_rt =
                                    RichText::new(format!("{kind_tag} {}", item.cached_name));
                                if state.is_stale() {
                                    name_rt = name_rt.color(Color32::GRAY);
                                }
                                if ui.selectable_label(selected, name_rt).clicked() {
                                    jump_to = Some(idx);
                                }
                            });
                        }
                    });

                if let Some(idx) = jump_to {
                    self.select_item(idx);
                }

                ui.separator();
                ui.horizontal_wrapped(|ui| {
                    if ui.small_button("+ Def Above").clicked() {
                        let new_idx = self.doc.insert_item(self.active_index, ItemKind::Def);
                        self.states.insert(new_idx, ItemRuntimeState::Unchecked);
                        self.mark_stale_from(new_idx + 1);
                        self.graph_version = self.graph_version.wrapping_add(1);
                        self.active_index = new_idx;
                        self.dep_map.focus_on(new_idx);
                        self.user_pinned_tab_for_item = None;
                        self.dispatch_edit_at(new_idx, false);
                    }
                    if ui.small_button("+ Def Below").clicked() {
                        let pos = (self.active_index + 1).min(self.doc.items.len());
                        let new_idx = self.doc.insert_item(pos, ItemKind::Def);
                        self.states.insert(new_idx, ItemRuntimeState::Unchecked);
                        self.mark_stale_from(new_idx + 1);
                        self.graph_version = self.graph_version.wrapping_add(1);
                        self.active_index = new_idx;
                        self.dep_map.focus_on(new_idx);
                        self.user_pinned_tab_for_item = None;
                        self.dispatch_edit_at(new_idx, false);
                    }
                    if ui.small_button("+ Rewrite").clicked() {
                        let pos = (self.active_index + 1).min(self.doc.items.len());
                        let new_idx = self.doc.insert_item(pos, ItemKind::Rewrite);
                        self.states.insert(new_idx, ItemRuntimeState::Unchecked);
                        self.mark_stale_from(new_idx + 1);
                        self.graph_version = self.graph_version.wrapping_add(1);
                        self.active_index = new_idx;
                        self.dep_map.focus_on(new_idx);
                        self.user_pinned_tab_for_item = None;
                        self.dispatch_edit_at(new_idx, false);
                    }
                });
                ui.horizontal_wrapped(|ui| {
                    if ui.small_button("Up").clicked() && self.active_index > 0 {
                        let from = self.active_index;
                        let to = from - 1;
                        if self.doc.move_item(from, to) {
                            let st = self.states.remove(from);
                            self.states.insert(to, st);
                            self.mark_stale_from(to);
                            self.graph_version = self.graph_version.wrapping_add(1);
                            self.active_index = to;
                            self.dep_map.focus_on(to);
                            self.dispatch_edit_at(to, self.auto_check_downstream);
                        }
                    }
                    if ui.small_button("Down").clicked()
                        && self.active_index + 1 < self.doc.items.len()
                    {
                        let from = self.active_index;
                        let to = from + 1;
                        if self.doc.move_item(from, to) {
                            let st = self.states.remove(from);
                            self.states.insert(to, st);
                            self.mark_stale_from(from);
                            self.graph_version = self.graph_version.wrapping_add(1);
                            self.active_index = to;
                            self.dep_map.focus_on(to);
                            self.dispatch_edit_at(from, self.auto_check_downstream);
                        }
                    }
                    if ui.small_button("Section").clicked() {
                        self.section_editor_open = !self.section_editor_open;
                        self.section_draft = self
                            .doc
                            .items
                            .get(self.active_index)
                            .and_then(|i| i.section.clone())
                            .unwrap_or_default();
                    }
                    if ui.small_button("Delete").clicked() && self.doc.items.len() > 1 {
                        let del_idx = self.active_index;
                        if let Some(next_idx) = self.doc.delete_item(del_idx) {
                            self.states.remove(del_idx);
                            let check_from = del_idx.min(self.doc.items.len() - 1);
                            self.mark_stale_from(check_from);
                            self.graph_version = self.graph_version.wrapping_add(1);
                            self.active_index = next_idx;
                            self.dep_map.focus_on(next_idx);
                            self.user_pinned_tab_for_item = None;
                            self.dispatch_edit_at(check_from, self.auto_check_downstream);
                        }
                    }
                });

                if self.section_editor_open {
                    ui.horizontal(|ui| {
                        ui.add(
                            egui::TextEdit::singleline(&mut self.section_draft)
                                .hint_text("Section title (blank clears)")
                                .desired_width(145.0),
                        );
                        if ui.small_button("Set").clicked() {
                            self.doc
                                .set_section(self.active_index, Some(self.section_draft.clone()));
                            self.graph_version = self.graph_version.wrapping_add(1);
                            self.section_editor_open = false;
                        }
                    });
                }
            });
    }

    fn render_editor(&mut self, ctx: &egui::Context) {
        egui::CentralPanel::default().show(ctx, |ui| {
            if let Some(ref err) = self.doc.parse_recovery_error {
                ui.colored_label(
                    Color32::from_rgb(235, 92, 92),
                    format!("File opened in recovery mode ({err}). Fix syntax and Save/Reload."),
                );
                ui.separator();
            }

            if self.doc.items.is_empty() {
                ui.label("No definitions in project.");
                return;
            }

            let idx = self.active_index.min(self.doc.items.len() - 1);
            let item_name = self.doc.items[idx].cached_name.clone();
            let item_section = self.doc.items[idx].section.clone();
            let leading_comments = extract_leading_comments(&self.doc.items[idx].leading_trivia);
            let item_state = self
                .states
                .get(idx)
                .cloned()
                .unwrap_or(ItemRuntimeState::Unchecked);

            ui.horizontal(|ui| {
                ui.heading(format!("#{}  {item_name}", idx + 1));
                if let Some(sec) = item_section {
                    ui.label(
                        RichText::new(format!("[{sec}]"))
                            .small()
                            .color(Color32::from_rgb(140, 170, 220)),
                    );
                }
                ui.separator();
                match &item_state {
                    ItemRuntimeState::Unchecked => {
                        paint_dot(ui, Color32::GRAY, false);
                        ui.colored_label(Color32::GRAY, "Unchecked");
                    }
                    ItemRuntimeState::Stale { .. } => {
                        paint_dot(ui, Color32::GRAY, false);
                        ui.colored_label(Color32::GRAY, "Stale (rechecking...)");
                    }
                    ItemRuntimeState::Checked {
                        report,
                        elapsed_ms,
                        ..
                    } => {
                        match &report.status {
                            ItemStatus::Ok { solved_holes, .. } => {
                                paint_dot(ui, Color32::from_rgb(80, 195, 115), true);
                                let msg = if solved_holes.is_empty() {
                                    "Checked OK".to_string()
                                } else {
                                    format!("Checked OK ({} solved hole(s))", solved_holes.len())
                                };
                                ui.colored_label(Color32::from_rgb(80, 195, 115), msg);
                            }
                            ItemStatus::HasHoles { holes, .. } => {
                                paint_dot(ui, Color32::from_rgb(235, 180, 64), true);
                                ui.colored_label(
                                    Color32::from_rgb(235, 180, 64),
                                    format!("{} Unsolved Hole(s)", holes.len()),
                                );
                            }
                            ItemStatus::Failed { .. } => {
                                paint_dot(ui, Color32::from_rgb(235, 92, 92), true);
                                ui.colored_label(Color32::from_rgb(235, 92, 92), "Failed");
                            }
                        }
                        ui.label(RichText::new(format!("({elapsed_ms} ms)")).small().weak());
                    }
                }
            });

            if !leading_comments.is_empty() {
                ui.add_space(4.0);
                egui::Frame::none()
                    .fill(Color32::from_rgba_unmultiplied(110, 140, 120, 18))
                    .inner_margin(egui::Margin::symmetric(8.0, 4.0))
                    .show(ui, |ui| {
                        ui.add(
                            egui::Label::new(
                                RichText::new(&leading_comments)
                                    .monospace()
                                    .size(12.0)
                                    .italics()
                                    .color(Color32::from_rgb(138, 165, 144)),
                            )
                            .wrap(),
                        );
                    });
            }
            ui.separator();

            // Gather underline spans from current report
            let mut hole_spans: Vec<Span> = Vec::new();
            let mut solved_hole_spans: Vec<Span> = Vec::new();
            let mut error_span: Option<Span> = None;
            let mut error_text: Option<String> = None;
            if let Some(rep) = item_state.report() {
                match &rep.status {
                    ItemStatus::HasHoles { holes, error } => {
                        hole_spans = holes.iter().map(|h| h.span).collect();
                        error_text = Some(error.clone());
                    }
                    ItemStatus::Failed { error, span, .. } => {
                        error_span = *span;
                        error_text = Some(error.clone());
                    }
                    ItemStatus::Ok { solved_holes, .. } => {
                        solved_hole_spans = solved_holes.iter().map(|h| h.span).collect();
                    }
                }
            }

            let diag_height = if error_text.is_some() { 96.0 } else { 28.0 };
            let editor_h = (ui.available_height() - diag_height).max(160.0);
            let dark_mode = ui.visuals().dark_mode;
            let mut source_buf = self.doc.items[idx].source.clone();

            let mut layouter = |ui: &egui::Ui, string: &str, wrap_width: f32| {
                let mut job = highlight_sigil(
                    string,
                    dark_mode,
                    error_span,
                    &hole_spans,
                    &solved_hole_spans,
                );
                job.wrap.max_width = wrap_width;
                ui.fonts(|f| f.layout_job(job))
            };

            let scroll_out = egui::ScrollArea::vertical()
                .id_salt(("editor_scroll", idx))
                .max_height(editor_h)
                .show(ui, |ui| {
                    let avail_w = ui.available_width();
                    let rows = ((editor_h - 8.0) / 18.0).floor().max(10.0) as usize;
                    let mut output = egui::TextEdit::multiline(&mut source_buf)
                        .id_source(("sigil_def_editor", self.doc.items[idx].id))
                        .code_editor()
                        .desired_width(f32::INFINITY)
                        .min_size(egui::vec2(avail_w, editor_h - 4.0))
                        .desired_rows(rows)
                        .layouter(&mut layouter)
                        .show(ui);

                    if let Some(jump_sp) = self.pending_cursor_jump.take() {
                        let start_c = source_buf[..jump_sp.start.min(source_buf.len())]
                            .chars()
                            .count();
                        let end_c = source_buf[..jump_sp.end.min(source_buf.len())]
                            .chars()
                            .count();
                        let range = egui::text::CCursorRange::two(
                            egui::text::CCursor::new(start_c),
                            egui::text::CCursor::new(end_c),
                        );
                        output.state.cursor.set_char_range(Some(range));
                        output.state.store(ui.ctx(), output.response.id);
                        output.response.request_focus();
                    }

                    output.response.changed()
                });

            if scroll_out.inner {
                self.doc.update_source(idx, source_buf);
                self.pending_edit_index = Some(idx);
                self.pending_edit_at = Some(Instant::now() + Duration::from_millis(150));
                self.pending_downstream_needed = false;
                self.pending_downstream_at = None;
            }

            ui.separator();
            if let Some(err) = error_text {
                egui::Frame::none()
                    .fill(Color32::from_rgba_unmultiplied(200, 60, 60, 24))
                    .stroke(Stroke::new(
                        1.0_f32,
                        Color32::from_rgba_unmultiplied(220, 80, 80, 90),
                    ))
                    .inner_margin(6.0)
                    .show(ui, |ui| {
                        ui.horizontal(|ui| {
                            ui.colored_label(Color32::from_rgb(235, 110, 110), "Diagnostic:");
                            if let Some(failed_target) = extract_failed_ref_name(&err) {
                                if let Some(target_idx) = self
                                    .doc
                                    .items
                                    .iter()
                                    .take(idx)
                                    .position(|it| it.cached_name == failed_target)
                                {
                                    if ui
                                        .small_button(format!("Jump to '{failed_target}'"))
                                        .clicked()
                                    {
                                        self.select_item(target_idx);
                                    }
                                }
                            }
                        });
                        egui::ScrollArea::vertical()
                            .id_salt("diag_scroll")
                            .max_height(56.0)
                            .show(ui, |ui| {
                                ui.add(
                                    egui::Label::new(
                                        RichText::new(err).monospace().size(12.5),
                                    )
                                    .wrap(),
                                );
                            });
                    });
            } else {
                ui.label(
                    RichText::new("Ctrl+S Save  |  Ctrl+O Open  |  Ctrl+Enter Check Now  |  Ctrl+M Dep Map")
                        .small()
                        .weak(),
                );
            }
        });
    }

    fn render_dep_map(&mut self, ctx: &egui::Context) {
        self.ensure_dep_graph();
        let active_idx = self.active_index;
        let action = egui::CentralPanel::default()
            .show(ctx, |ui| self.dep_map.render_center(ui, active_idx))
            .inner;
        if let DepMapAction::OpenInEditor(idx) = action {
            self.select_item(idx);
            self.center_view = CenterView::Editor;
        }
    }

    fn render_inspector(&mut self, ctx: &egui::Context) {
        egui::SidePanel::right("inspector_panel")
            .default_width(350.0)
            .min_width(270.0)
            .show(ctx, |ui| {
                let idx = self.active_index.min(self.doc.items.len().saturating_sub(1));
                let item_state = self
                    .states
                    .get(idx)
                    .cloned()
                    .unwrap_or(ItemRuntimeState::Unchecked);

                let holes_tab_label = match item_state.report().map(|r| &r.status) {
                    Some(ItemStatus::HasHoles { holes, .. }) => format!("Holes ({})", holes.len()),
                    Some(ItemStatus::Ok { solved_holes, .. }) if !solved_holes.is_empty() => {
                        format!("Holes ({} solved)", solved_holes.len())
                    }
                    _ => "Holes".to_string(),
                };

                ui.horizontal(|ui| {
                    if ui
                        .selectable_label(
                            self.inspector_tab == InspectorTab::Holes,
                            holes_tab_label,
                        )
                        .clicked()
                    {
                        self.inspector_tab = InspectorTab::Holes;
                        self.user_pinned_tab_for_item = Some(idx);
                    }
                    if ui
                        .selectable_label(
                            self.inspector_tab == InspectorTab::Scope,
                            "Type & Scope",
                        )
                        .clicked()
                    {
                        self.inspector_tab = InspectorTab::Scope;
                        self.user_pinned_tab_for_item = Some(idx);
                    }
                    if ui
                        .selectable_label(self.inspector_tab == InspectorTab::Deps, "Deps")
                        .clicked()
                    {
                        self.inspector_tab = InspectorTab::Deps;
                        self.user_pinned_tab_for_item = Some(idx);
                    }
                    if ui
                        .selectable_label(
                            self.inspector_tab == InspectorTab::Scratchpad,
                            "Scratchpad",
                        )
                        .clicked()
                    {
                        self.inspector_tab = InspectorTab::Scratchpad;
                        self.user_pinned_tab_for_item = Some(idx);
                    }
                });
                if matches!(self.inspector_tab, InspectorTab::Holes | InspectorTab::Scope) {
                    ui.horizontal(|ui| {
                        if ui
                            .checkbox(&mut self.show_normalized_types, "Show normalized")
                            .changed()
                        {
                            self.graph_version = self.graph_version.wrapping_add(1);
                        }
                    });
                }
                ui.separator();

                match self.inspector_tab {
                    InspectorTab::Holes => self.render_holes_tab(ui, idx, &item_state),
                    InspectorTab::Scope => self.render_scope_tab(ui, idx, &item_state),
                    InspectorTab::Deps => self.render_deps_tab(ui, idx),
                    InspectorTab::Scratchpad => self.render_scratchpad_tab(ui, idx),
                }
            });
    }

    fn render_holes_tab(&mut self, ui: &mut egui::Ui, idx: usize, state: &ItemRuntimeState) {
        let Some(rep) = state.report() else {
            ui.label("Checking...");
            return;
        };

        let item_src = self
            .doc
            .items
            .get(idx)
            .map(|i| i.source.as_str())
            .unwrap_or("");
        let turnstile = if self.has_unicode_math_font {
            "⊢"
        } else {
            "|-"
        };

        match &rep.status {
            ItemStatus::HasHoles { holes, .. } => {
                let mut fill_action: Option<(Span, String)> = None;
                let mut probe_hole: Option<usize> = None;

                egui::ScrollArea::vertical()
                    .id_salt("holes_scroll")
                    .auto_shrink([false, false])
                    .show(ui, |ui| {
                        for (h_idx, hole) in holes.iter().enumerate() {
                            let (line, col) = line_col(item_src, hole.span.start);
                            egui::Frame::group(ui.style()).show(ui, |ui| {
                                ui.horizontal(|ui| {
                                    ui.label(
                                        RichText::new(format!(
                                            "Hole #{} (line {line}, col {col})",
                                            h_idx + 1
                                        ))
                                        .strong()
                                        .color(Color32::from_rgb(240, 190, 75)),
                                    );
                                    ui.with_layout(
                                        egui::Layout::right_to_left(egui::Align::Center),
                                        |ui| {
                                            if ui.small_button("Jump").clicked() {
                                                self.pending_cursor_jump = Some(hole.span);
                                            }
                                            if ui.small_button("Probe").clicked() {
                                                probe_hole = Some(h_idx);
                                            }
                                        },
                                    );
                                });
                                ui.separator();

                                if hole.context.is_empty() {
                                    ui.label(RichText::new("(empty local context)").small().weak());
                                } else {
                                    egui::Grid::new(("hole_ctx_grid", hole.id))
                                        .num_columns(2)
                                        .spacing([8.0, 3.0])
                                        .show(ui, |ui| {
                                            for entry in &hole.context {
                                                let ty_str = if self.show_normalized_types {
                                                    &entry.ty_norm
                                                } else {
                                                    &entry.ty
                                                };
                                                ui.label(
                                                    RichText::new(&entry.name)
                                                        .monospace()
                                                        .strong()
                                                        .color(Color32::from_rgb(130, 200, 255)),
                                                );
                                                ui.add(
                                                    egui::Label::new(
                                                        RichText::new(format!(": {ty_str}"))
                                                            .monospace(),
                                                    )
                                                    .wrap(),
                                                );
                                                ui.end_row();
                                            }
                                        });
                                }

                                ui.separator();
                                let exp_str = if self.show_normalized_types {
                                    &hole.expected_ty_norm
                                } else {
                                    &hole.expected_ty
                                };
                                ui.horizontal_wrapped(|ui| {
                                    ui.label(RichText::new(turnstile).strong().monospace());
                                    ui.add(
                                        egui::Label::new(
                                            RichText::new(exp_str)
                                                .monospace()
                                                .strong()
                                                .color(Color32::from_rgb(120, 225, 165)),
                                        )
                                        .wrap(),
                                    );
                                });

                                ui.add_space(4.0);
                                let draft = self.hole_fill_drafts.entry(hole.id).or_default();
                                ui.horizontal(|ui| {
                                    let resp = ui.add(
                                        egui::TextEdit::singleline(draft)
                                            .hint_text("Fill `_` with term...")
                                            .font(egui::TextStyle::Monospace)
                                            .desired_width((ui.available_width() - 48.0).max(80.0)),
                                    );
                                    let enter = resp.lost_focus()
                                        && ui.input(|i| i.key_pressed(Key::Enter));
                                    if (ui.small_button("Fill").clicked() || enter)
                                        && !draft.trim().is_empty()
                                    {
                                        fill_action = Some((hole.span, draft.clone()));
                                    }
                                });
                            });
                            ui.add_space(6.0);
                        }
                    });

                if let Some((span, replacement)) = fill_action {
                    self.replace_hole_span(idx, span, &replacement, true);
                }
                if let Some(h_idx) = probe_hole {
                    self.scratch_hole_index = Some(h_idx);
                    self.inspector_tab = InspectorTab::Scratchpad;
                    self.user_pinned_tab_for_item = Some(idx);
                }
            }
            ItemStatus::Ok { solved_holes, .. } if !solved_holes.is_empty() => {
                let mut inline_action: Option<(Span, String)> = None;
                ui.label(
                    RichText::new("Elaborator solved every `_` in this definition:")
                        .small()
                        .weak(),
                );
                ui.add_space(4.0);
                egui::ScrollArea::vertical()
                    .id_salt("solved_holes_scroll")
                    .auto_shrink([false, false])
                    .show(ui, |ui| {
                        for (h_idx, hole) in solved_holes.iter().enumerate() {
                            let (line, col) = line_col(item_src, hole.span.start);
                            egui::Frame::group(ui.style()).show(ui, |ui| {
                                ui.horizontal(|ui| {
                                    ui.label(
                                        RichText::new(format!(
                                            "Solved Hole #{} (line {line}, col {col})",
                                            h_idx + 1
                                        ))
                                        .strong()
                                        .color(Color32::from_rgb(80, 195, 115)),
                                    );
                                    ui.with_layout(
                                        egui::Layout::right_to_left(egui::Align::Center),
                                        |ui| {
                                            if ui.small_button("Jump").clicked() {
                                                self.pending_cursor_jump = Some(hole.span);
                                            }
                                            if ui.small_button("Inline").clicked() {
                                                inline_action =
                                                    Some((hole.span, hole.solution.clone()));
                                            }
                                        },
                                    );
                                });
                                ui.separator();
                                let sol_str = if self.show_normalized_types {
                                    &hole.solution_norm
                                } else {
                                    &hole.solution
                                };
                                let ty_str = if self.show_normalized_types {
                                    &hole.ty_norm
                                } else {
                                    &hole.ty
                                };
                                ui.add(
                                    egui::Label::new(
                                        RichText::new(format!("= {sol_str}"))
                                            .monospace()
                                            .strong()
                                            .color(Color32::from_rgb(130, 225, 165)),
                                    )
                                    .wrap(),
                                );
                                ui.add(
                                    egui::Label::new(
                                        RichText::new(format!(": {ty_str}"))
                                            .monospace()
                                            .weak(),
                                    )
                                    .wrap(),
                                );
                            });
                            ui.add_space(6.0);
                        }
                    });
                if let Some((span, solution)) = inline_action {
                    self.replace_hole_span(idx, span, &solution, true);
                }
            }
            _ => {
                ui.label(RichText::new("No `_` holes in this definition.").weak());
            }
        }
    }

    fn render_scope_tab(
        &mut self,
        ui: &mut egui::Ui,
        idx: usize,
        state: &ItemRuntimeState,
    ) {
        let Some(rep) = state.report() else {
            ui.label("Type & scope information will appear once checked.");
            return;
        };

        let (scope_preview, active_rewrites) = match state {
            ItemRuntimeState::Checked {
                scope_preview,
                active_rewrites,
                ..
            } => (scope_preview.as_slice(), active_rewrites.as_slice()),
            _ => (&[][..], &[][..]),
        };

        ui.label(RichText::new("Elaborated Type").strong());
        match &rep.status {
            ItemStatus::Ok {
                elaborated_ty,
                elaborated_ty_norm,
                rule_id,
                ..
            } => {
                if let Some(id) = rule_id {
                    ui.label(format!("Admitted rewrite rule #{id}"));
                } else {
                    let chosen = if self.show_normalized_types {
                        elaborated_ty_norm.as_deref().or(elaborated_ty.as_deref())
                    } else {
                        elaborated_ty.as_deref()
                    };
                    if let Some(ty) = chosen {
                        egui::Frame::group(ui.style()).show(ui, |ui| {
                            ui.add(egui::Label::new(RichText::new(ty).monospace()).wrap());
                        });
                    }
                }
            }
            _ => {
                ui.label(RichText::new("(not elaborated -- fix errors or holes)").weak());
            }
        }

        ui.add_space(4.0);
        ui.horizontal_wrapped(|ui| {
            ui.label(
                RichText::new(format!(
                    "Dependencies: {} type, {} unfolded",
                    rep.deps.type_deps.len(),
                    rep.deps.body_deps.len()
                ))
                .small()
                .weak(),
            );
            if ui.small_button("Inspect Deps").clicked() {
                self.inspector_tab = InspectorTab::Deps;
                self.user_pinned_tab_for_item = Some(idx);
            }
            if ui.small_button("Dep Map").clicked() {
                self.center_view = CenterView::DepMap;
                self.dep_map.focus_on(idx);
            }
        });

        ui.add_space(6.0);
        ui.label(
            RichText::new(format!("Active Rewrite Rules ({})", active_rewrites.len())).strong(),
        );
        if active_rewrites.is_empty() {
            ui.label(RichText::new("None").small().weak());
        } else {
            ui.horizontal_wrapped(|ui| {
                for r in active_rewrites {
                    ui.code(r);
                }
            });
        }

        ui.add_space(6.0);
        ui.separator();
        ui.label(
            RichText::new(format!("Prior Definitions in Scope ({})", scope_preview.len()))
                .strong(),
        );
        ui.add(
            egui::TextEdit::singleline(&mut self.scope_search)
                .hint_text("Filter scope...")
                .desired_width(f32::INFINITY),
        );

        let filter = self.scope_search.to_lowercase();
        egui::ScrollArea::vertical()
            .id_salt("scope_scroll")
            .auto_shrink([false, false])
            .show(ui, |ui| {
                for (name, ty_opt, failed) in scope_preview.iter().rev() {
                    if !filter.is_empty() && !name.to_lowercase().contains(&filter) {
                        continue;
                    }
                    let expanded = self.expanded_scope_names.contains(name);
                    let marker = if *failed {
                        "!"
                    } else if expanded {
                        "v"
                    } else {
                        ">"
                    };
                    if ui
                        .selectable_label(expanded, format!("{marker} {name}"))
                        .clicked()
                    {
                        if expanded {
                            self.expanded_scope_names.remove(name);
                        } else {
                            self.expanded_scope_names.insert(name.clone());
                        }
                    }
                    if expanded {
                        if let Some(ty) = ty_opt {
                            ui.indent(("scope_ty", name), |ui| {
                                ui.add(
                                    egui::Label::new(RichText::new(ty).monospace().size(12.0))
                                        .wrap(),
                                );
                            });
                        } else {
                            ui.indent(("scope_fail", name), |ui| {
                                ui.colored_label(Color32::from_rgb(235, 92, 92), "(failed)");
                            });
                        }
                    }
                }
            });
    }

    fn render_deps_tab(&mut self, ui: &mut egui::Ui, idx: usize) {
        self.ensure_dep_graph();
        if idx >= self.dep_map.graph.nodes.len() {
            ui.label("No definition selected.");
            return;
        }

        let dir_up = self.dep_map.graph.direct_upstream(idx, true, true);
        let dir_down = self.dep_map.graph.direct_downstream(idx, true, true);
        let tr_up = self.dep_map.graph.transitive_upstream(idx, true, true);
        let tr_down = self.dep_map.graph.transitive_downstream(idx, true, true);

        let up_rows: Vec<(usize, String, bool, NodeStatus, DepEdgeKind)> = dir_up
            .iter()
            .filter_map(|e| {
                self.dep_map.graph.nodes.get(e.from).map(|n| {
                    (e.from, n.name.clone(), n.is_rewrite, n.status, e.kind())
                })
            })
            .collect();
        let down_rows: Vec<(usize, String, bool, NodeStatus, DepEdgeKind)> = dir_down
            .iter()
            .filter_map(|e| {
                self.dep_map.graph.nodes.get(e.to).map(|n| {
                    (e.to, n.name.clone(), n.is_rewrite, n.status, e.kind())
                })
            })
            .collect();

        ui.horizontal_wrapped(|ui| {
            ui.label(
                RichText::new(format!(
                    "{} up ({} total)  |  {} down ({} total)",
                    up_rows.len(),
                    tr_up.len(),
                    down_rows.len(),
                    tr_down.len()
                ))
                .small()
                .weak(),
            );
            ui.with_layout(egui::Layout::right_to_left(egui::Align::Center), |ui| {
                if ui.small_button("View in Dep Map").clicked() {
                    self.center_view = CenterView::DepMap;
                    self.dep_map.focus_on(idx);
                }
            });
        });
        ui.add_space(4.0);

        let mut jump_to: Option<usize> = None;
        egui::ScrollArea::vertical()
            .id_salt("deps_tab_scroll")
            .auto_shrink([false, false])
            .show(ui, |ui| {
                ui.label(
                    RichText::new(format!("Depends on ({} direct)", up_rows.len())).strong(),
                );
                if up_rows.is_empty() {
                    ui.label(RichText::new("None (leaf definition)").small().weak());
                } else {
                    for &(u, ref name, is_rw, status, kind) in &up_rows {
                        ui.horizontal(|ui| {
                            paint_dot(ui, status.color(), status.is_filled());
                            let tag = if is_rw { "rw" } else { "def" };
                            if ui
                                .selectable_label(false, format!("#{} {tag} {name}", u + 1))
                                .clicked()
                            {
                                jump_to = Some(u);
                            }
                            render_edge_kind_pill(ui, kind);
                        });
                    }
                }

                ui.add_space(8.0);
                ui.separator();
                ui.add_space(4.0);
                ui.label(
                    RichText::new(format!(
                        "Used by ({} direct, {} transitive)",
                        down_rows.len(),
                        tr_down.len()
                    ))
                    .strong(),
                );
                if down_rows.is_empty() {
                    ui.label(RichText::new("None (no downstream dependents)").small().weak());
                } else {
                    for &(v, ref name, is_rw, status, kind) in &down_rows {
                        ui.horizontal(|ui| {
                            paint_dot(ui, status.color(), status.is_filled());
                            let tag = if is_rw { "rw" } else { "def" };
                            if ui
                                .selectable_label(false, format!("#{} {tag} {name}", v + 1))
                                .clicked()
                            {
                                jump_to = Some(v);
                            }
                            render_edge_kind_pill(ui, kind);
                        });
                    }
                }
            });

        if let Some(target) = jump_to {
            self.select_item(target);
        }
    }

    fn render_scratchpad_tab(&mut self, ui: &mut egui::Ui, idx: usize) {
        ui.horizontal(|ui| {
            ui.selectable_value(&mut self.scratch_mode, ScratchMode::TypeOf, "Type");
            ui.selectable_value(&mut self.scratch_mode, ScratchMode::Norm, "Norm");
            ui.selectable_value(&mut self.scratch_mode, ScratchMode::Whnf, "WHNF");
            ui.selectable_value(&mut self.scratch_mode, ScratchMode::Conv, "Conv (==)");
        });

        ui.horizontal(|ui| {
            if let Some(h) = self.scratch_hole_index {
                ui.colored_label(
                    Color32::from_rgb(240, 190, 75),
                    format!("Scope: inside Hole #{}", h + 1),
                );
                if ui.small_button("Top-level").clicked() {
                    self.scratch_hole_index = None;
                }
            } else {
                let name = self
                    .doc
                    .items
                    .get(idx)
                    .map(|i| i.cached_name.as_str())
                    .unwrap_or("?");
                ui.label(RichText::new(format!("Scope: after #{name}")).small().weak());
            }
        });

        let hint = match self.scratch_mode {
            ScratchMode::Conv => "LHS expression...",
            _ => "Expression (e.g. bnot btrue)...",
        };
        let lhs_resp = ui.add(
            egui::TextEdit::multiline(&mut self.scratch_input)
                .id_source("scratch_lhs_input")
                .hint_text(hint)
                .code_editor()
                .desired_rows(3)
                .desired_width(f32::INFINITY),
        );
        let mut rhs_focused = false;
        if self.scratch_mode == ScratchMode::Conv {
            let rhs_resp = ui.add(
                egui::TextEdit::multiline(&mut self.scratch_rhs)
                    .id_source("scratch_rhs_input")
                    .hint_text("RHS expression...")
                    .code_editor()
                    .desired_rows(2)
                    .desired_width(f32::INFINITY),
            );
            rhs_focused = rhs_resp.has_focus();
        }

        let run_shortcut = (lhs_resp.has_focus() || rhs_focused)
            && ui.input_mut(|i| i.consume_key(Modifiers::COMMAND, Key::Enter));

        ui.horizontal(|ui| {
            if (ui.button("Run (Ctrl+Enter)").clicked() || run_shortcut)
                && !self.scratch_input.trim().is_empty()
            {
                self.trigger_scratchpad();
            }
            if !self.scratch_history.is_empty() && ui.small_button("Clear").clicked() {
                self.scratch_history.clear();
            }
        });

        ui.separator();
        egui::ScrollArea::vertical()
            .id_salt("scratch_history_scroll")
            .auto_shrink([false, false])
            .show(ui, |ui| {
                for entry in &self.scratch_history {
                    egui::Frame::group(ui.style()).show(ui, |ui| {
                        ui.horizontal(|ui| {
                            ui.label(
                                RichText::new(&entry.query_label)
                                    .monospace()
                                    .strong()
                                    .size(12.5),
                            );
                            ui.with_layout(
                                egui::Layout::right_to_left(egui::Align::Center),
                                |ui| {
                                    ui.label(
                                        RichText::new(format!("{} ms", entry.elapsed_ms))
                                            .small()
                                            .weak(),
                                    );
                                },
                            );
                        });
                        ui.label(RichText::new(&entry.scope_label).small().weak());
                        match &entry.result {
                            Ok(out) => {
                                if let Some(eq) = out.convertible {
                                    let (txt, col) = if eq {
                                        ("== Convertible (true)", Color32::from_rgb(80, 195, 115))
                                    } else {
                                        (
                                            "!= Not convertible (false)",
                                            Color32::from_rgb(235, 92, 92),
                                        )
                                    };
                                    ui.colored_label(col, txt);
                                }
                                if let Some(ref val) = out.value {
                                    ui.add(
                                        egui::Label::new(
                                            RichText::new(format!("= {val}")).monospace(),
                                        )
                                        .wrap(),
                                    );
                                }
                                if let Some(ref ty) = out.ty {
                                    ui.add(
                                        egui::Label::new(
                                            RichText::new(format!(": {ty}")).monospace().weak(),
                                        )
                                        .wrap(),
                                    );
                                }
                                if let Some(ref detail) = out.detail {
                                    ui.label(RichText::new(detail).small());
                                }
                            }
                            Err(err) => {
                                ui.colored_label(Color32::from_rgb(235, 92, 92), err);
                            }
                        }
                    });
                    ui.add_space(4.0);
                }
            });
    }
}

impl eframe::App for SigilApp {
    fn update(&mut self, ctx: &egui::Context, _frame: &mut eframe::Frame) {
        self.poll_worker();
        self.process_debounced_checks(ctx);

        let ctrl_s = ctx.input_mut(|i| i.consume_key(Modifiers::COMMAND, Key::S));
        let ctrl_o = ctx.input_mut(|i| i.consume_key(Modifiers::COMMAND, Key::O));
        let ctrl_m = ctx.input_mut(|i| i.consume_key(Modifiers::COMMAND, Key::M));
        if ctrl_s {
            self.save_file(false);
        }
        if ctrl_o {
            self.open_file_dialog();
        }
        if ctrl_m {
            match self.center_view {
                CenterView::Editor => {
                    self.center_view = CenterView::DepMap;
                    self.dep_map.focus_on(self.active_index);
                }
                CenterView::DepMap => {
                    self.center_view = CenterView::Editor;
                }
            }
        }

        self.render_top_bar(ctx);
        self.render_outline(ctx);
        self.render_inspector(ctx);
        match self.center_view {
            CenterView::Editor => self.render_editor(ctx),
            CenterView::DepMap => self.render_dep_map(ctx),
        }

        // Global Ctrl+Enter recheck (runs after Scratchpad had first chance to consume it)
        if ctx.input_mut(|i| i.consume_key(Modifiers::COMMAND, Key::Enter)) {
            let idx = self.active_index;
            self.pending_edit_index = None;
            self.pending_edit_at = None;
            self.pending_downstream_needed = false;
            self.pending_downstream_at = None;
            self.dispatch_edit_at(idx, true);
        }

        if self.show_raw_modal {
            let mut open = true;
            let mut full_src = self.doc.to_source();
            egui::Window::new("Raw .sig Preview (Read-Only)")
                .open(&mut open)
                .default_width(680.0)
                .default_height(480.0)
                .show(ctx, |ui| {
                    egui::ScrollArea::vertical()
                        .id_salt("raw_preview_scroll")
                        .show(ui, |ui| {
                            ui.add_enabled(
                                false,
                                egui::TextEdit::multiline(&mut full_src)
                                    .code_editor()
                                    .desired_width(f32::INFINITY),
                            );
                        });
                });
            self.show_raw_modal = open;
        }
    }
}

fn paint_dot(ui: &mut egui::Ui, color: Color32, filled: bool) {
    let (rect, _) = ui.allocate_exact_size(egui::vec2(10.0, 14.0), egui::Sense::hover());
    let center = rect.center();
    if filled {
        ui.painter().circle_filled(center, 4.0, color);
    } else {
        ui.painter()
            .circle_stroke(center, 3.8, Stroke::new(1.3_f32, color));
    }
}

fn render_edge_kind_pill(ui: &mut egui::Ui, kind: DepEdgeKind) {
    let (label, color) = match kind {
        DepEdgeKind::BodyUnfolded => ("unfolded", Color32::from_rgb(238, 165, 65)),
        DepEdgeKind::RewriteProof => ("rewrite", Color32::from_rgb(185, 130, 235)),
        DepEdgeKind::TypeOnly => ("type", Color32::from_rgb(125, 165, 215)),
    };
    ui.label(RichText::new(label).small().monospace().color(color));
}

fn render_outline_badge(ui: &mut egui::Ui, kind: StatusBadgeKind) {
    match kind {
        StatusBadgeKind::Ok => {
            paint_dot(ui, Color32::from_rgb(80, 195, 115), true);
        }
        StatusBadgeKind::Holes(n) => {
            ui.colored_label(
                Color32::from_rgb(235, 180, 64),
                RichText::new(format!("?{n}")).monospace().small().strong(),
            );
        }
        StatusBadgeKind::Poisoned => {
            paint_dot(ui, Color32::from_rgb(220, 125, 80), false);
        }
        StatusBadgeKind::Failed => {
            paint_dot(ui, Color32::from_rgb(235, 92, 92), true);
        }
        StatusBadgeKind::Stale => {
            paint_dot(ui, Color32::GRAY, false);
        }
    }
}

fn extract_leading_comments(trivia: &str) -> String {
    let mut lines = Vec::new();
    for line in trivia.lines() {
        let trimmed = line.trim();
        let is_section = trimmed
            .strip_prefix("--")
            .or_else(|| trimmed.strip_prefix("//"))
            .is_some_and(|rest| rest.trim_start().starts_with("@section"));
        if is_section {
            continue;
        }
        if trimmed.starts_with("--") || trimmed.starts_with("//") {
            lines.push(trimmed);
        }
    }
    lines.join("\n")
}

fn extract_failed_ref_name(err: &str) -> Option<&str> {
    let prefix = "reference to failed definition '";
    let start = err.find(prefix)? + prefix.len();
    let rest = &err[start..];
    let end = rest.find('\'')?;
    Some(&rest[..end])
}

fn install_unicode_fallback_fonts(ctx: &egui::Context) -> bool {
    let candidates: &[&str] = &[
        r"C:\Windows\Fonts\seguisym.ttf",
        r"C:\Windows\Fonts\segoeui.ttf",
        "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
        "/usr/share/fonts/TTF/DejaVuSans.ttf",
        "/System/Library/Fonts/Apple Symbols.ttf",
    ];
    let mut fonts = FontDefinitions::default();
    let mut loaded_any = false;
    for (idx, path) in candidates.iter().enumerate() {
        if let Ok(bytes) = std::fs::read(path) {
            let key = format!("sys_unicode_fallback_{idx}");
            fonts.font_data.insert(key.clone(), FontData::from_owned(bytes));
            if let Some(fam) = fonts.families.get_mut(&FontFamily::Proportional) {
                fam.push(key.clone());
            }
            if let Some(fam) = fonts.families.get_mut(&FontFamily::Monospace) {
                fam.push(key);
            }
            loaded_any = true;
        }
    }
    if loaded_any {
        ctx.set_fonts(fonts);
    }
    loaded_any
}
