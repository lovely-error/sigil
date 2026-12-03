use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

use eframe::egui::{self, Align2, Color32, FontId, Pos2, Rect, RichText, Rounding, Sense, Shape, Stroke, Vec2};
use sigil_neo::check::{ItemCheckReport, ItemStatus};

use crate::document::{ItemKind, ProjectDoc};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NodeStatus {
    Ok,
    Holes(usize),
    Poisoned,
    Failed,
    Stale,
}

impl NodeStatus {
    pub fn color(self) -> Color32 {
        match self {
            NodeStatus::Ok => Color32::from_rgb(80, 195, 115),
            NodeStatus::Holes(_) => Color32::from_rgb(235, 180, 64),
            NodeStatus::Poisoned => Color32::from_rgb(220, 125, 80),
            NodeStatus::Failed => Color32::from_rgb(235, 92, 92),
            NodeStatus::Stale => Color32::GRAY,
        }
    }

    pub fn is_filled(self) -> bool {
        !matches!(self, NodeStatus::Poisoned | NodeStatus::Stale)
    }
}

#[derive(Debug, Clone)]
pub struct NodeSnapshot<'a> {
    pub report: Option<&'a ItemCheckReport>,
    pub def_slot: Option<usize>,
    pub status: NodeStatus,
    pub elaborated_ty: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DepEdgeKind {
    TypeOnly,
    BodyUnfolded,
    RewriteProof,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DepEdge {
    pub from: usize,
    pub to: usize,
    pub is_type_ref: bool,
    pub is_body_unfolded: bool,
    pub is_rewrite: bool,
}

impl DepEdge {
    pub fn matches_filter(&self, show_type: bool, show_unfolded: bool) -> bool {
        if self.is_body_unfolded && self.is_type_ref {
            show_unfolded || show_type
        } else if self.is_body_unfolded {
            show_unfolded
        } else {
            show_type
        }
    }

    pub fn kind(&self) -> DepEdgeKind {
        if self.is_rewrite && !self.is_body_unfolded {
            DepEdgeKind::RewriteProof
        } else if self.is_body_unfolded {
            DepEdgeKind::BodyUnfolded
        } else {
            DepEdgeKind::TypeOnly
        }
    }

    pub fn color(&self) -> Color32 {
        match self.kind() {
            DepEdgeKind::BodyUnfolded => Color32::from_rgb(238, 165, 65),
            DepEdgeKind::RewriteProof => Color32::from_rgb(185, 130, 235),
            DepEdgeKind::TypeOnly => Color32::from_rgb(105, 155, 210),
        }
    }
}

#[derive(Debug, Clone)]
pub struct DepNodeInfo {
    pub name: String,
    pub is_rewrite: bool,
    pub section: Option<String>,
    pub elaborated_ty: Option<String>,
    pub status: NodeStatus,
}

#[derive(Debug, Clone, Default)]
pub struct DepGraph {
    pub nodes: Vec<DepNodeInfo>,
    /// `upstream[v]` holds edges `(u -> v)` where `u < v`.
    pub upstream: Vec<Vec<DepEdge>>,
    /// `downstream[u]` holds edges `(u -> v)` where `u < v`.
    pub downstream: Vec<Vec<DepEdge>>,
}

impl DepGraph {
    pub fn build(doc: &ProjectDoc, snapshots: &[NodeSnapshot<'_>]) -> Self {
        let n = doc.items.len();
        let mut nodes = Vec::with_capacity(n);
        let mut slot_to_item: HashMap<usize, usize> = HashMap::new();
        let mut first_def_by_name: HashMap<String, usize> = HashMap::new();
        let mut current_section: Option<String> = None;

        for idx in 0..n {
            let item = &doc.items[idx];
            if let Some(ref sec) = item.section {
                current_section = Some(sec.clone());
            }
            let snap = snapshots.get(idx);
            let def_slot = snap.and_then(|s| s.def_slot);
            if let Some(slot) = def_slot {
                slot_to_item.entry(slot).or_insert(idx);
            }
            if item.kind == ItemKind::Def {
                first_def_by_name
                    .entry(item.cached_name.clone())
                    .or_insert(idx);
            }
            let elaborated_ty = snap.and_then(|s| s.elaborated_ty.clone()).or_else(|| {
                snap.and_then(|s| s.report).and_then(|r| match &r.status {
                    ItemStatus::Ok { elaborated_ty, .. } => elaborated_ty.clone(),
                    _ => None,
                })
            });
            nodes.push(DepNodeInfo {
                name: item.cached_name.clone(),
                is_rewrite: item.kind == ItemKind::Rewrite,
                section: current_section.clone(),
                elaborated_ty,
                status: snap.map(|s| s.status).unwrap_or(NodeStatus::Stale),
            });
        }

        let mut upstream = vec![Vec::new(); n];
        let mut downstream = vec![Vec::new(); n];

        for v in 0..n {
            let Some(report) = snapshots.get(v).and_then(|s| s.report) else {
                continue;
            };
            let mut deps_for_v: BTreeMap<usize, (bool, bool)> = BTreeMap::new();

            for &slot in &report.deps.type_deps {
                if let Some(&u) = slot_to_item.get(&slot) {
                    if u < v {
                        let e = deps_for_v.entry(u).or_insert((false, false));
                        e.0 = true;
                    }
                }
            }
            for &slot in &report.deps.body_deps {
                if let Some(&u) = slot_to_item.get(&slot) {
                    if u < v {
                        let e = deps_for_v.entry(u).or_insert((false, false));
                        e.1 = true;
                    }
                }
            }
            for rname in &report.deps.ref_names {
                if let Some(&u) = first_def_by_name.get(rname) {
                    if u < v {
                        let e = deps_for_v.entry(u).or_insert((false, false));
                        e.0 = true;
                    }
                }
            }

            let is_rewrite = doc.items[v].kind == ItemKind::Rewrite;
            for (u, (is_type_ref, is_body_unfolded)) in deps_for_v {
                let edge = DepEdge {
                    from: u,
                    to: v,
                    is_type_ref,
                    is_body_unfolded,
                    is_rewrite,
                };
                upstream[v].push(edge);
                downstream[u].push(edge);
            }
        }

        Self {
            nodes,
            upstream,
            downstream,
        }
    }

    pub fn direct_upstream(&self, v: usize, show_type: bool, show_unfolded: bool) -> Vec<DepEdge> {
        self.upstream
            .get(v)
            .map(|edges| {
                edges
                    .iter()
                    .copied()
                    .filter(|e| e.matches_filter(show_type, show_unfolded))
                    .collect()
            })
            .unwrap_or_default()
    }

    pub fn direct_downstream(
        &self,
        u: usize,
        show_type: bool,
        show_unfolded: bool,
    ) -> Vec<DepEdge> {
        self.downstream
            .get(u)
            .map(|edges| {
                edges
                    .iter()
                    .copied()
                    .filter(|e| e.matches_filter(show_type, show_unfolded))
                    .collect()
            })
            .unwrap_or_default()
    }

    pub fn transitive_upstream(
        &self,
        start: usize,
        show_type: bool,
        show_unfolded: bool,
    ) -> HashSet<usize> {
        let mut visited = HashSet::new();
        if start >= self.nodes.len() {
            return visited;
        }
        let mut queue = VecDeque::new();
        queue.push_back(start);
        while let Some(cur) = queue.pop_front() {
            for e in &self.upstream[cur] {
                if e.matches_filter(show_type, show_unfolded) && visited.insert(e.from) {
                    queue.push_back(e.from);
                }
            }
        }
        visited
    }

    pub fn transitive_downstream(
        &self,
        start: usize,
        show_type: bool,
        show_unfolded: bool,
    ) -> HashSet<usize> {
        let mut visited = HashSet::new();
        if start >= self.nodes.len() {
            return visited;
        }
        let mut queue = VecDeque::new();
        queue.push_back(start);
        while let Some(cur) = queue.pop_front() {
            for e in &self.downstream[cur] {
                if e.matches_filter(show_type, show_unfolded) && visited.insert(e.to) {
                    queue.push_back(e.to);
                }
            }
        }
        visited
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DepMapScope {
    Focus,
    Full,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FocusDepth {
    Direct,
    Transitive,
}

#[derive(Debug, Clone)]
pub struct LayoutNode {
    pub item_index: usize,
    pub rect: Rect,
}

#[derive(Debug, Clone)]
pub struct DagLayout {
    pub nodes: Vec<LayoutNode>,
    pub node_by_item: HashMap<usize, usize>,
    pub edges: Vec<DepEdge>,
    pub bounds: Rect,
}

impl Default for DagLayout {
    fn default() -> Self {
        Self {
            nodes: Vec::new(),
            node_by_item: HashMap::new(),
            edges: Vec::new(),
            bounds: Rect::from_min_size(Pos2::ZERO, Vec2::new(200.0, 100.0)),
        }
    }
}

const NODE_W: f32 = 172.0;
const NODE_H: f32 = 34.0;
const LAYER_GAP_X: f32 = 76.0;
const NODE_GAP_Y: f32 = 16.0;

impl DagLayout {
    pub fn compute(
        graph: &DepGraph,
        scope: DepMapScope,
        focus_depth: FocusDepth,
        focus_item: usize,
        show_type: bool,
        show_unfolded: bool,
    ) -> Self {
        let n = graph.nodes.len();
        if n == 0 {
            return Self::default();
        }
        let focus = focus_item.min(n - 1);

        let mut visible_set = HashSet::new();
        match scope {
            DepMapScope::Full => {
                for i in 0..n {
                    visible_set.insert(i);
                }
            }
            DepMapScope::Focus => {
                visible_set.insert(focus);
                match focus_depth {
                    FocusDepth::Direct => {
                        for e in graph.direct_upstream(focus, show_type, show_unfolded) {
                            visible_set.insert(e.from);
                        }
                        for e in graph.direct_downstream(focus, show_type, show_unfolded) {
                            visible_set.insert(e.to);
                        }
                    }
                    FocusDepth::Transitive => {
                        visible_set.extend(graph.transitive_upstream(
                            focus,
                            show_type,
                            show_unfolded,
                        ));
                        visible_set.extend(graph.transitive_downstream(
                            focus,
                            show_type,
                            show_unfolded,
                        ));
                    }
                }
            }
        }

        let mut visible: Vec<usize> = visible_set.iter().copied().collect();
        visible.sort_unstable();

        let mut edges = Vec::new();
        for &u in &visible {
            for &e in &graph.downstream[u] {
                if e.matches_filter(show_type, show_unfolded) && visible_set.contains(&e.to) {
                    edges.push(e);
                }
            }
        }

        // Longest-path layering; edges strictly satisfy e.from < e.to.
        let mut layer_of: HashMap<usize, usize> = HashMap::with_capacity(visible.len());
        for &v in &visible {
            let mut l = 0usize;
            for &e in &graph.upstream[v] {
                if e.matches_filter(show_type, show_unfolded) {
                    if let Some(&ul) = layer_of.get(&e.from) {
                        l = l.max(ul + 1);
                    }
                }
            }
            layer_of.insert(v, l);
        }

        let max_layer = layer_of.values().copied().max().unwrap_or(0);
        let mut layers: Vec<Vec<usize>> = vec![Vec::new(); max_layer + 1];
        for &v in &visible {
            layers[layer_of[&v]].push(v);
        }

        // Barycenter crossing minimization (forward + backward sweeps).
        if layers.len() > 1 {
            let mut pos_in_layer: HashMap<usize, f32> = HashMap::with_capacity(visible.len());
            for layer in &layers {
                for (i, &v) in layer.iter().enumerate() {
                    pos_in_layer.insert(v, i as f32);
                }
            }

            for _ in 0..3 {
                for l in 1..layers.len() {
                    layers[l].sort_by(|&a, &b| {
                        let ba = barycenter_pos(
                            &graph.upstream[a],
                            true,
                            show_type,
                            show_unfolded,
                            &visible_set,
                            &pos_in_layer,
                        );
                        let bb = barycenter_pos(
                            &graph.upstream[b],
                            true,
                            show_type,
                            show_unfolded,
                            &visible_set,
                            &pos_in_layer,
                        );
                        ba.total_cmp(&bb).then_with(|| a.cmp(&b))
                    });
                    for (i, &v) in layers[l].iter().enumerate() {
                        pos_in_layer.insert(v, i as f32);
                    }
                }

                for l in (0..layers.len() - 1).rev() {
                    layers[l].sort_by(|&a, &b| {
                        let ba = barycenter_pos(
                            &graph.downstream[a],
                            false,
                            show_type,
                            show_unfolded,
                            &visible_set,
                            &pos_in_layer,
                        );
                        let bb = barycenter_pos(
                            &graph.downstream[b],
                            false,
                            show_type,
                            show_unfolded,
                            &visible_set,
                            &pos_in_layer,
                        );
                        ba.total_cmp(&bb).then_with(|| a.cmp(&b))
                    });
                    for (i, &v) in layers[l].iter().enumerate() {
                        pos_in_layer.insert(v, i as f32);
                    }
                }
            }
        }

        let mut nodes = Vec::with_capacity(visible.len());
        let mut node_by_item = HashMap::with_capacity(visible.len());
        let mut min_x = f32::INFINITY;
        let mut min_y = f32::INFINITY;
        let mut max_x = f32::NEG_INFINITY;
        let mut max_y = f32::NEG_INFINITY;

        for (l_idx, layer) in layers.iter().enumerate() {
            if layer.is_empty() {
                continue;
            }
            let x = l_idx as f32 * (NODE_W + LAYER_GAP_X);
            let total_h = layer.len() as f32 * NODE_H + (layer.len() - 1) as f32 * NODE_GAP_Y;
            let start_y = -0.5 * total_h;
            for (row, &item_idx) in layer.iter().enumerate() {
                let y = start_y + row as f32 * (NODE_H + NODE_GAP_Y);
                let rect = Rect::from_min_size(Pos2::new(x, y), Vec2::new(NODE_W, NODE_H));
                min_x = min_x.min(rect.min.x);
                min_y = min_y.min(rect.min.y);
                max_x = max_x.max(rect.max.x);
                max_y = max_y.max(rect.max.y);
                let out_idx = nodes.len();
                node_by_item.insert(item_idx, out_idx);
                nodes.push(LayoutNode {
                    item_index: item_idx,
                    rect,
                });
            }
        }

        let bounds = if nodes.is_empty() {
            Rect::from_min_size(Pos2::ZERO, Vec2::new(NODE_W, NODE_H))
        } else {
            Rect::from_min_max(
                Pos2::new(min_x - 24.0, min_y - 24.0),
                Pos2::new(max_x + 24.0, max_y + 24.0),
            )
        };

        Self {
            nodes,
            node_by_item,
            edges,
            bounds,
        }
    }
}

fn barycenter_pos(
    edges: &[DepEdge],
    use_from: bool,
    show_type: bool,
    show_unfolded: bool,
    visible_set: &HashSet<usize>,
    pos_in_layer: &HashMap<usize, f32>,
) -> f32 {
    let mut sum = 0.0f32;
    let mut count = 0u32;
    for e in edges {
        if !e.matches_filter(show_type, show_unfolded) {
            continue;
        }
        let neighbor = if use_from { e.from } else { e.to };
        if visible_set.contains(&neighbor) {
            if let Some(&p) = pos_in_layer.get(&neighbor) {
                sum += p;
                count += 1;
            }
        }
    }
    if count == 0 {
        f32::INFINITY
    } else {
        sum / count as f32
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DepMapAction {
    None,
    OpenInEditor(usize),
}

pub struct DepMapState {
    pub scope: DepMapScope,
    pub focus_depth: FocusDepth,
    pub show_type_edges: bool,
    pub show_unfolded_edges: bool,
    pub focus_item: usize,
    pub selected_item: Option<usize>,
    pub pan: Vec2,
    pub zoom: f32,
    pub needs_fit: bool,
    cached_graph_version: u64,
    pub graph: DepGraph,
    layout_key: Option<(u64, DepMapScope, FocusDepth, usize, bool, bool)>,
    pub layout: DagLayout,
}

impl Default for DepMapState {
    fn default() -> Self {
        Self {
            scope: DepMapScope::Focus,
            focus_depth: FocusDepth::Transitive,
            show_type_edges: true,
            show_unfolded_edges: true,
            focus_item: 0,
            selected_item: Some(0),
            pan: Vec2::ZERO,
            zoom: 1.0,
            needs_fit: true,
            cached_graph_version: u64::MAX,
            graph: DepGraph::default(),
            layout_key: None,
            layout: DagLayout::default(),
        }
    }
}

impl DepMapState {
    pub fn sync_graph(
        &mut self,
        doc: &ProjectDoc,
        snapshots: &[NodeSnapshot<'_>],
        graph_version: u64,
    ) {
        if self.cached_graph_version != graph_version {
            self.graph = DepGraph::build(doc, snapshots);
            self.cached_graph_version = graph_version;
            self.layout_key = None;
        }
        let n = self.graph.nodes.len();
        if n == 0 {
            self.focus_item = 0;
            self.selected_item = None;
        } else {
            self.focus_item = self.focus_item.min(n - 1);
            if let Some(sel) = self.selected_item {
                if sel >= n {
                    self.selected_item = Some(self.focus_item);
                }
            }
        }
    }

    pub fn focus_on(&mut self, idx: usize) {
        self.focus_item = idx;
        self.selected_item = Some(idx);
        self.needs_fit = true;
    }

    fn ensure_layout(&mut self) {
        let key = (
            self.cached_graph_version,
            self.scope,
            self.focus_depth,
            self.focus_item,
            self.show_type_edges,
            self.show_unfolded_edges,
        );
        if self.layout_key != Some(key) {
            self.layout = DagLayout::compute(
                &self.graph,
                self.scope,
                self.focus_depth,
                self.focus_item,
                self.show_type_edges,
                self.show_unfolded_edges,
            );
            self.layout_key = Some(key);
        }
    }

    fn fit_to_rect(&mut self, canvas_rect: Rect) {
        let bounds = self.layout.bounds;
        let bw = bounds.width().max(1.0);
        let bh = bounds.height().max(1.0);
        let avail_w = (canvas_rect.width() - 32.0).max(64.0);
        let avail_h = (canvas_rect.height() - 32.0).max(64.0);
        self.zoom = (avail_w / bw).min(avail_h / bh).clamp(0.35, 1.25);
        let center_world = bounds.center();
        self.pan = canvas_rect.center().to_vec2() - center_world.to_vec2() * self.zoom;
        self.needs_fit = false;
    }

    fn center_on_item(&mut self, item_idx: usize, canvas_rect: Rect) {
        if let Some(&ni) = self.layout.node_by_item.get(&item_idx) {
            let world_c = self.layout.nodes[ni].rect.center();
            self.pan = canvas_rect.center().to_vec2() - world_c.to_vec2() * self.zoom;
        } else {
            self.fit_to_rect(canvas_rect);
        }
    }

    fn world_to_screen(&self, p: Pos2) -> Pos2 {
        Pos2::new(p.x * self.zoom + self.pan.x, p.y * self.zoom + self.pan.y)
    }

    fn rect_to_screen(&self, r: Rect) -> Rect {
        Rect::from_min_max(self.world_to_screen(r.min), self.world_to_screen(r.max))
    }

    pub fn render_center(&mut self, ui: &mut egui::Ui, active_editor_idx: usize) -> DepMapAction {
        let mut action = DepMapAction::None;
        let mut center_item_req: Option<usize> = None;

        if self.graph.nodes.is_empty() {
            ui.label("No definitions in project.");
            return action;
        }

        // 1. Controls bar
        ui.horizontal_wrapped(|ui| {
            ui.label(RichText::new("Scope:").small().weak());
            if ui
                .selectable_label(self.scope == DepMapScope::Focus, "Focus")
                .clicked()
            {
                if self.scope != DepMapScope::Focus {
                    self.scope = DepMapScope::Focus;
                    self.needs_fit = true;
                }
            }
            if ui
                .selectable_label(self.scope == DepMapScope::Full, "Full")
                .clicked()
            {
                if self.scope != DepMapScope::Full {
                    self.scope = DepMapScope::Full;
                    self.selected_item = None;
                    self.needs_fit = true;
                }
            }

            if self.scope == DepMapScope::Focus {
                ui.separator();
                if ui
                    .selectable_label(self.focus_depth == FocusDepth::Direct, "Direct")
                    .clicked()
                {
                    if self.focus_depth != FocusDepth::Direct {
                        self.focus_depth = FocusDepth::Direct;
                        self.needs_fit = true;
                    }
                }
                if ui
                    .selectable_label(self.focus_depth == FocusDepth::Transitive, "Transitive")
                    .clicked()
                {
                    if self.focus_depth != FocusDepth::Transitive {
                        self.focus_depth = FocusDepth::Transitive;
                        self.needs_fit = true;
                    }
                }
            }

            ui.separator();
            paint_edge_swatch(ui, Color32::from_rgb(105, 155, 210));
            ui.checkbox(&mut self.show_type_edges, "Type / Ref");
            paint_edge_swatch(ui, Color32::from_rgb(238, 165, 65));
            ui.checkbox(&mut self.show_unfolded_edges, "Body Unfolded");

            ui.with_layout(egui::Layout::right_to_left(egui::Align::Center), |ui| {
                ui.label(
                    RichText::new(format!("{:.0}%", self.zoom * 100.0))
                        .small()
                        .monospace()
                        .weak(),
                );
                if ui.small_button("+").clicked() {
                    self.zoom = (self.zoom * 1.2).clamp(0.25, 2.5);
                }
                if ui.small_button("-").clicked() {
                    self.zoom = (self.zoom / 1.2).clamp(0.25, 2.5);
                }
                if ui.small_button("Center").clicked() {
                    center_item_req = Some(self.selected_item.unwrap_or(self.focus_item));
                }
                if ui.small_button("Fit").clicked() {
                    self.needs_fit = true;
                }
            });
        });

        self.ensure_layout();

        // 2. Selection & stats strip
        let inspect_idx = self
            .selected_item
            .unwrap_or(self.focus_item)
            .min(self.graph.nodes.len() - 1);
        let dir_up = self.graph.direct_upstream(inspect_idx, true, true);
        let dir_down = self.graph.direct_downstream(inspect_idx, true, true);
        let unfolded_down = dir_down.iter().filter(|e| e.is_body_unfolded).count();
        let node_info = &self.graph.nodes[inspect_idx];
        let kind_tag = if node_info.is_rewrite { "rw" } else { "def" };
        let node_label = format!("#{} {} {}", inspect_idx + 1, kind_tag, node_info.name);
        let stats_label = format!(
            "|  {} up, {} down ({} unfolded)  |  {} visible nodes, {} edges",
            dir_up.len(),
            dir_down.len(),
            unfolded_down,
            self.layout.nodes.len(),
            self.layout.edges.len(),
        );
        let can_focus_here = self.scope == DepMapScope::Focus && inspect_idx != self.focus_item;
        let visible_node_count = self.layout.nodes.len();
        let _ = visible_node_count;

        ui.horizontal_wrapped(|ui| {
            ui.label(RichText::new(&node_label).strong());
            ui.label(RichText::new(&stats_label).small().weak());
            ui.with_layout(egui::Layout::right_to_left(egui::Align::Center), |ui| {
                if ui.small_button("Open in Editor").clicked() {
                    action = DepMapAction::OpenInEditor(inspect_idx);
                }
                if can_focus_here && ui.small_button("Focus Here").clicked() {
                    self.focus_on(inspect_idx);
                }
            });
        });
        ui.separator();

        // 3. Interactive Canvas
        let avail = ui.available_size();
        let canvas_size = Vec2::new(avail.x.max(120.0), avail.y.max(120.0));
        let (canvas_rect, response) = ui.allocate_exact_size(canvas_size, Sense::click_and_drag());

        if self.needs_fit {
            self.fit_to_rect(canvas_rect);
        } else if let Some(c_idx) = center_item_req {
            self.center_on_item(c_idx, canvas_rect);
        }

        // Scroll-to-zoom anchored at cursor
        if response.hovered() {
            let scroll_y = ui.input(|i| i.smooth_scroll_delta.y);
            if scroll_y.abs() > 0.1 {
                let factor = (1.0 + scroll_y * 0.0018).clamp(0.75, 1.35);
                let old_zoom = self.zoom;
                let new_zoom = (old_zoom * factor).clamp(0.25, 2.5);
                if (new_zoom - old_zoom).abs() > f32::EPSILON {
                    let anchor = ui
                        .input(|i| i.pointer.hover_pos())
                        .unwrap_or_else(|| canvas_rect.center());
                    let world_at_anchor = (anchor.to_vec2() - self.pan) / old_zoom;
                    self.zoom = new_zoom;
                    self.pan = anchor.to_vec2() - world_at_anchor * new_zoom;
                }
            }
        }

        // Drag to pan
        if response.dragged() {
            self.pan += response.drag_delta();
        }

        // Hit-test nodes
        let pointer_pos = ui.input(|i| i.pointer.hover_pos());
        let mut hovered_item: Option<usize> = None;
        if let Some(p) = pointer_pos {
            if canvas_rect.contains(p) {
                for lnode in &self.layout.nodes {
                    if self.rect_to_screen(lnode.rect).contains(p) {
                        hovered_item = Some(lnode.item_index);
                        break;
                    }
                }
            }
        }

        if response.double_clicked() {
            if let Some(idx) = hovered_item {
                action = DepMapAction::OpenInEditor(idx);
            }
        } else if response.clicked() {
            self.selected_item = hovered_item;
        }

        // Cone highlight around hovered -> selected node (if any)
        let anchor_item = hovered_item.or(self.selected_item);
        let (hi_up, hi_down) = match anchor_item {
            Some(a) => (
                self.graph.transitive_upstream(
                    a,
                    self.show_type_edges,
                    self.show_unfolded_edges,
                ),
                self.graph.transitive_downstream(
                    a,
                    self.show_type_edges,
                    self.show_unfolded_edges,
                ),
            ),
            None => (HashSet::new(), HashSet::new()),
        };

        let painter = ui.painter().with_clip_rect(canvas_rect);
        painter.rect_filled(canvas_rect, 4.0_f32, Color32::from_rgb(17, 19, 24));
        painter.rect_stroke(
            canvas_rect,
            4.0_f32,
            Stroke::new(1.0_f32, Color32::from_rgb(45, 50, 62)),
        );

        let is_edge_highlighted = |e: &DepEdge| -> bool {
            let Some(a) = anchor_item else {
                return true;
            };
            (e.from == a || hi_up.contains(&e.from)) && (e.to == a || hi_up.contains(&e.to))
                || (e.from == a || hi_down.contains(&e.from))
                    && (e.to == a || hi_down.contains(&e.to))
        };

        // Paint edges (hide edges outside the active cone)
        for e in &self.layout.edges {
            if !is_edge_highlighted(e) {
                continue;
            }
            let Some(&fi) = self.layout.node_by_item.get(&e.from) else {
                continue;
            };
            let Some(&ti) = self.layout.node_by_item.get(&e.to) else {
                continue;
            };
            let fr = self.rect_to_screen(self.layout.nodes[fi].rect);
            let tr = self.rect_to_screen(self.layout.nodes[ti].rect);

            let p0 = Pos2::new(fr.max.x + 1.0, fr.center().y);
            let p3 = Pos2::new(tr.min.x - 2.0, tr.center().y);
            let dx = (p3.x - p0.x).abs();
            let ctrl_dx = (dx * 0.45).clamp(24.0 * self.zoom, 150.0 * self.zoom);
            let c1 = Pos2::new(p0.x + ctrl_dx, p0.y);
            let c2 = Pos2::new(p3.x - ctrl_dx, p3.y);

            let color = e.color();
            let base_w = match e.kind() {
                DepEdgeKind::BodyUnfolded => 2.1,
                DepEdgeKind::RewriteProof => 1.8,
                DepEdgeKind::TypeOnly => 1.4,
            };
            let width = base_w * self.zoom.clamp(0.65, 1.35);

            painter.add(egui::epaint::CubicBezierShape::from_points_stroke(
                [p0, c1, c2, p3],
                false,
                Color32::TRANSPARENT,
                Stroke::new(width, color),
            ));

            // Arrowhead at p3
            let mut dir = p3 - c2;
            if dir.length_sq() < 1e-3 {
                dir = p3 - p0;
            }
            if dir.length_sq() > 1e-3 {
                let dir = dir.normalized();
                let perp = Vec2::new(-dir.y, dir.x);
                let len = 6.5 * self.zoom.clamp(0.65, 1.25);
                let half = 3.2 * self.zoom.clamp(0.65, 1.25);
                let tip = p3 + dir * 1.0;
                let base = tip - dir * len;
                painter.add(Shape::convex_polygon(
                    vec![tip, base + perp * half, base - perp * half],
                    color,
                    Stroke::NONE,
                ));
            }
        }

        // Paint nodes
        let font_size = (12.0 * self.zoom).clamp(8.5, 15.0);
        let small_font_size = (10.0 * self.zoom).clamp(7.0, 12.0);
        let rounding = Rounding::same((5.0 * self.zoom).clamp(2.0, 8.0));

        for lnode in &self.layout.nodes {
            let idx = lnode.item_index;
            let info = &self.graph.nodes[idx];
            let srect = self.rect_to_screen(lnode.rect);
            if !canvas_rect.intersects(srect) {
                continue;
            }

            let in_cone = match anchor_item {
                Some(a) => idx == a || hi_up.contains(&idx) || hi_down.contains(&idx),
                None => true,
            };
            if !in_cone {
                painter.rect_stroke(
                    srect,
                    rounding,
                    Stroke::new(1.0_f32, Color32::from_rgb(44, 50, 62)),
                );
                continue;
            }

            let is_selected = self.selected_item == Some(idx);
            let is_hovered = hovered_item == Some(idx);
            let is_active_editor = idx == active_editor_idx;
            let is_focus = self.scope == DepMapScope::Focus && idx == self.focus_item;

            let fill = if is_focus {
                Color32::from_rgb(38, 46, 62)
            } else if is_hovered {
                Color32::from_rgb(40, 45, 58)
            } else {
                Color32::from_rgb(28, 32, 40)
            };
            let (stroke_col, stroke_w) = if is_selected {
                (Color32::from_rgb(245, 200, 95), 2.0_f32)
            } else if is_hovered {
                (Color32::from_rgb(160, 195, 240), 1.6_f32)
            } else if is_active_editor {
                (Color32::from_rgb(90, 175, 250), 1.5_f32)
            } else {
                (Color32::from_rgb(60, 66, 82), 1.0_f32)
            };

            painter.rect_filled(srect, rounding, fill);
            painter.rect_stroke(srect, rounding, Stroke::new(stroke_w, stroke_col));

            // Status dot
            let dot_r = (3.8 * self.zoom).clamp(2.2, 5.0);
            let dot_c = Pos2::new(srect.min.x + 11.0 * self.zoom, srect.center().y);
            let dot_col = info.status.color();
            if info.status.is_filled() {
                painter.circle_filled(dot_c, dot_r, dot_col);
            } else {
                painter.circle_stroke(dot_c, dot_r, Stroke::new(1.3_f32, dot_col));
            }

            let text_clip = Rect::from_min_max(
                Pos2::new(srect.min.x + 19.0 * self.zoom, srect.min.y + 2.0),
                Pos2::new(srect.max.x - 5.0 * self.zoom, srect.max.y - 2.0),
            );
            let node_painter = painter.with_clip_rect(canvas_rect.intersect(text_clip));
            let tag = if info.is_rewrite { "rw" } else { "def" };
            let tag_col = if info.is_rewrite {
                Color32::from_rgb(185, 130, 235)
            } else {
                Color32::from_rgb(130, 145, 170)
            };
            let name_col = Color32::from_rgb(228, 232, 240);

            let tag_pos = Pos2::new(text_clip.min.x, srect.center().y);
            node_painter.text(
                tag_pos,
                Align2::LEFT_CENTER,
                tag,
                FontId::monospace(small_font_size),
                tag_col,
            );
            let name_pos = Pos2::new(
                text_clip.min.x + (if info.is_rewrite { 20.0 } else { 25.0 }) * self.zoom,
                srect.center().y,
            );
            node_painter.text(
                name_pos,
                Align2::LEFT_CENTER,
                &info.name,
                FontId::monospace(font_size),
                name_col,
            );
        }

        // Hover tooltip
        if let Some(h_idx) = hovered_item {
            let info = &self.graph.nodes[h_idx];
            let up = self.graph.direct_upstream(h_idx, true, true);
            let down = self.graph.direct_downstream(h_idx, true, true);
            let tr_up = self.graph.transitive_upstream(h_idx, true, true);
            let tr_down = self.graph.transitive_downstream(h_idx, true, true);
            let tag = if info.is_rewrite { "rewrite" } else { "def" };

            response.on_hover_ui_at_pointer(|ui| {
                ui.set_max_width(360.0);
                ui.label(
                    RichText::new(format!("#{} {} {}", h_idx + 1, tag, info.name))
                        .strong()
                        .monospace(),
                );
                if let Some(ref sec) = info.section {
                    ui.label(RichText::new(format!("Section: {sec}")).small().weak());
                }
                if let Some(ref ty) = info.elaborated_ty {
                    let preview: String = ty.chars().take(180).collect();
                    let suffix = if ty.chars().count() > 180 { "..." } else { "" };
                    ui.add(
                        egui::Label::new(
                            RichText::new(format!(": {preview}{suffix}"))
                                .small()
                                .monospace()
                                .weak(),
                        )
                        .wrap(),
                    );
                }
                ui.separator();
                ui.label(
                    RichText::new(format!(
                        "Upstream: {} direct ({} total)  |  Downstream: {} direct ({} total)",
                        up.len(),
                        tr_up.len(),
                        down.len(),
                        tr_down.len(),
                    ))
                    .small(),
                );
                ui.label(
                    RichText::new("Click: inspect cone  |  Double-click: open in Editor")
                        .small()
                        .weak(),
                );
            });
        } else {
            // Subtle bottom-left hint
            painter.text(
                Pos2::new(canvas_rect.min.x + 10.0, canvas_rect.max.y - 10.0),
                Align2::LEFT_BOTTOM,
                "Drag: pan  |  Scroll: zoom  |  Click: highlight cone  |  Double-click: open in Editor",
                FontId::proportional(11.0),
                Color32::from_rgb(120, 128, 145),
            );
        }

        action
    }
}

fn paint_edge_swatch(ui: &mut egui::Ui, color: Color32) {
    let (rect, _) = ui.allocate_exact_size(Vec2::new(14.0, 12.0), Sense::hover());
    let y = rect.center().y;
    ui.painter().line_segment(
        [Pos2::new(rect.min.x, y), Pos2::new(rect.max.x, y)],
        Stroke::new(2.2_f32, color),
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use sigil_neo::check::{Checker, ItemDeps};
    use sigil_neo::parser::parse_program;

    fn make_snap<'a>(
        report: Option<&'a ItemCheckReport>,
        def_slot: Option<usize>,
        status: NodeStatus,
    ) -> NodeSnapshot<'a> {
        NodeSnapshot {
            report,
            def_slot,
            status,
            elaborated_ty: None,
        }
    }

    #[test]
    fn dep_graph_resolves_slots_across_rewrites_and_parse_errors() {
        let src = "\
            def A : * = Unit;\n\
            def bad : * = Unit;\n\
            def B : A = ();\n\
            rewrite B;\n\
            def C : A = B;\n";
        let mut doc = ProjectDoc::from_source(None, src);
        doc.update_source(1, "def bad = (".to_string());
        assert_eq!(doc.items.len(), 5);
        // Items: 0=A (slot 0), 1=bad (parse err, slot None), 2=B (slot 1), 3=rw B (slot None), 4=C (slot 2)
        let rep0 = ItemCheckReport {
            name: "A".into(),
            is_rewrite: false,
            status: ItemStatus::Ok {
                elaborated_ty: Some("*".into()),
                elaborated_ty_norm: Some("*".into()),
                rule_id: None,
                solved_holes: Vec::new(),
            },
            deps: ItemDeps::default(),
        };
        let rep1 = ItemCheckReport {
            name: "<item 2>".into(),
            is_rewrite: false,
            status: ItemStatus::Failed {
                error: "parse error".into(),
                span: None,
                rewrite_reject: None,
            },
            deps: ItemDeps::default(),
        };
        let rep2 = ItemCheckReport {
            name: "B".into(),
            is_rewrite: false,
            status: ItemStatus::Ok {
                elaborated_ty: Some("A".into()),
                elaborated_ty_norm: Some("Unit".into()),
                rule_id: None,
                solved_holes: Vec::new(),
            },
            deps: ItemDeps {
                type_deps: vec![0],
                body_deps: vec![],
                ref_names: vec!["A".into()],
            },
        };
        let rep3 = ItemCheckReport {
            name: "B".into(),
            is_rewrite: true,
            status: ItemStatus::Failed {
                error: "not an equation".into(),
                span: None,
                rewrite_reject: None,
            },
            deps: ItemDeps {
                type_deps: vec![1],
                body_deps: vec![],
                ref_names: vec!["B".into()],
            },
        };
        let rep4 = ItemCheckReport {
            name: "C".into(),
            is_rewrite: false,
            status: ItemStatus::Ok {
                elaborated_ty: Some("A".into()),
                elaborated_ty_norm: Some("Unit".into()),
                rule_id: None,
                solved_holes: Vec::new(),
            },
            deps: ItemDeps {
                type_deps: vec![0, 1],
                body_deps: vec![1],
                ref_names: vec!["A".into(), "B".into()],
            },
        };
        let snaps = vec![
            make_snap(Some(&rep0), Some(0), NodeStatus::Ok),
            make_snap(Some(&rep1), None, NodeStatus::Failed),
            make_snap(Some(&rep2), Some(1), NodeStatus::Ok),
            make_snap(Some(&rep3), None, NodeStatus::Failed),
            make_snap(Some(&rep4), Some(2), NodeStatus::Ok),
        ];

        let graph = DepGraph::build(&doc, &snaps);
        assert_eq!(graph.nodes.len(), 5);
        // B (idx 2) -> A (idx 0)
        assert_eq!(graph.upstream[2].len(), 1);
        assert_eq!(graph.upstream[2][0].from, 0);
        // rewrite B (idx 3) -> B (idx 2, NOT idx 1!)
        assert_eq!(graph.upstream[3].len(), 1);
        assert_eq!(graph.upstream[3][0].from, 2);
        assert!(graph.upstream[3][0].is_rewrite);
        assert_eq!(graph.upstream[3][0].kind(), DepEdgeKind::RewriteProof);
        // C (idx 4) -> A (idx 0, type) and B (idx 2, type + body_unfolded)
        assert_eq!(graph.upstream[4].len(), 2);
        assert_eq!(graph.upstream[4][0].from, 0);
        assert!(!graph.upstream[4][0].is_body_unfolded);
        assert_eq!(graph.upstream[4][1].from, 2);
        assert!(graph.upstream[4][1].is_body_unfolded);
        assert_eq!(graph.upstream[4][1].kind(), DepEdgeKind::BodyUnfolded);
    }

    #[test]
    fn dep_graph_distinguishes_type_vs_body_unfolded_and_transitive_cones() {
        let src = "\
            def A : * = Unit;\n\
            def B : A = ();\n\
            def C : A -> A = \\x. B;\n\
            def D : A = C ();\n";
        let doc = ProjectDoc::from_source(None, src);
        let r0 = ItemCheckReport {
            name: "A".into(),
            is_rewrite: false,
            status: ItemStatus::Ok {
                elaborated_ty: None,
                elaborated_ty_norm: None,
                rule_id: None,
                solved_holes: Vec::new(),
            },
            deps: ItemDeps::default(),
        };
        let r1 = ItemCheckReport {
            name: "B".into(),
            is_rewrite: false,
            status: ItemStatus::Ok {
                elaborated_ty: None,
                elaborated_ty_norm: None,
                rule_id: None,
                solved_holes: Vec::new(),
            },
            deps: ItemDeps {
                type_deps: vec![0],
                body_deps: vec![],
                ref_names: vec!["A".into()],
            },
        };
        let r2 = ItemCheckReport {
            name: "C".into(),
            is_rewrite: false,
            status: ItemStatus::Ok {
                elaborated_ty: None,
                elaborated_ty_norm: None,
                rule_id: None,
                solved_holes: Vec::new(),
            },
            deps: ItemDeps {
                type_deps: vec![0, 1],
                body_deps: vec![],
                ref_names: vec!["A".into(), "B".into()],
            },
        };
        let r3 = ItemCheckReport {
            name: "D".into(),
            is_rewrite: false,
            status: ItemStatus::Ok {
                elaborated_ty: None,
                elaborated_ty_norm: None,
                rule_id: None,
                solved_holes: Vec::new(),
            },
            deps: ItemDeps {
                type_deps: vec![0, 2],
                body_deps: vec![2],
                ref_names: vec!["A".into(), "C".into()],
            },
        };
        let snaps = vec![
            make_snap(Some(&r0), Some(0), NodeStatus::Ok),
            make_snap(Some(&r1), Some(1), NodeStatus::Ok),
            make_snap(Some(&r2), Some(2), NodeStatus::Ok),
            make_snap(Some(&r3), Some(3), NodeStatus::Ok),
        ];

        let graph = DepGraph::build(&doc, &snaps);
        // All edges enabled from A: B, C, D all reachable
        let down_all = graph.transitive_downstream(0, true, true);
        assert_eq!(down_all, HashSet::from([1, 2, 3]));
        // Note: edge (A -> D) has is_type_ref = true, is_body_unfolded = false,
        // and (C -> D) has BOTH is_type_ref = true AND is_body_unfolded = true.
        // Filtering to only non-type-ref unfolded edges (`show_type = false, show_unfolded = true`):
        let down_unfold_from_c = graph.transitive_downstream(2, false, true);
        assert_eq!(down_unfold_from_c, HashSet::from([3]));
        assert!(graph.transitive_downstream(1, false, true).is_empty());
        assert_eq!(
            graph.transitive_upstream(3, true, true),
            HashSet::from([0, 1, 2])
        );
    }

    #[test]
    fn dag_layout_orders_layers_and_fits_focus_and_full() {
        let nat_src = include_str!("../../../examples/nat.sig");
        let doc = ProjectDoc::from_source(None, nat_src);
        let items = parse_program(nat_src).unwrap();
        let mut checker = Checker::new();
        let mut reports = Vec::with_capacity(items.len());
        let mut slots = Vec::with_capacity(items.len());
        for item in items {
            let is_rw = matches!(item, sigil_neo::parser::SItem::Rewrite { .. });
            let next_slot = checker.gnames.len();
            let rep = checker.check_item(item, nat_src);
            slots.push(if is_rw { None } else { Some(next_slot) });
            reports.push(rep);
        }
        let snaps: Vec<NodeSnapshot<'_>> = reports
            .iter()
            .zip(slots.iter())
            .map(|(r, &s)| make_snap(Some(r), s, NodeStatus::Ok))
            .collect();

        let graph = DepGraph::build(&doc, &snaps);
        let full = DagLayout::compute(&graph, DepMapScope::Full, FocusDepth::Transitive, 0, true, true);
        assert_eq!(full.nodes.len(), graph.nodes.len());

        for edge in &full.edges {
            let fi = full.node_by_item[&edge.from];
            let ti = full.node_by_item[&edge.to];
            assert!(
                full.nodes[fi].rect.max.x < full.nodes[ti].rect.min.x,
                "edge {} -> {} did not advance layers ({:?} vs {:?})",
                edge.from,
                edge.to,
                full.nodes[fi].rect,
                full.nodes[ti].rect
            );
        }

        // Verify no overlaps within any layer column and all coords finite
        let mut by_col: HashMap<u32, Vec<Rect>> = HashMap::new();
        for n in &full.nodes {
            assert!(n.rect.min.x.is_finite() && n.rect.min.y.is_finite());
            assert!(n.rect.max.x.is_finite() && n.rect.max.y.is_finite());
            by_col.entry(n.rect.min.x.to_bits()).or_default().push(n.rect);
        }
        for rects in by_col.values() {
            for i in 0..rects.len() {
                for j in (i + 1)..rects.len() {
                    assert!(
                        !rects[i].intersects(rects[j]),
                        "overlapping rects in column: {:?} vs {:?}",
                        rects[i],
                        rects[j]
                    );
                }
            }
        }

        // Focus Direct & Transitive on `wplus`
        let wplus_idx = doc
            .items
            .iter()
            .position(|it| it.cached_name == "wplus")
            .expect("wplus exists in nat.sig");
        let focus_dir = DagLayout::compute(
            &graph,
            DepMapScope::Focus,
            FocusDepth::Direct,
            wplus_idx,
            true,
            true,
        );
        let focus_tr = DagLayout::compute(
            &graph,
            DepMapScope::Focus,
            FocusDepth::Transitive,
            wplus_idx,
            true,
            true,
        );
        assert!(focus_dir.nodes.len() <= focus_tr.nodes.len());
        assert!(focus_tr.nodes.len() <= full.nodes.len());
        assert!(focus_dir.node_by_item.contains_key(&wplus_idx));
    }
}
