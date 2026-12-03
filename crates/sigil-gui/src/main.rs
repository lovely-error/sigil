mod app;
mod dep_map;
mod document;
mod highlight;
mod worker;

use std::path::PathBuf;

fn main() -> eframe::Result {
    let initial_path = std::env::args_os().nth(1).map(PathBuf::from);
    let options = eframe::NativeOptions {
        viewport: eframe::egui::ViewportBuilder::default()
            .with_inner_size([1360.0, 840.0])
            .with_min_inner_size([920.0, 560.0]),
        ..Default::default()
    };
    eframe::run_native(
        "Sigil Neo Workbench",
        options,
        Box::new(move |cc| Ok(Box::new(app::SigilApp::new(cc, initial_path)))),
    )
}
