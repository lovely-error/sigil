use eframe::egui::{self, Color32, FontId, Stroke, TextFormat};
use sigil_neo::lexer::{lex, Span, TokKind};

pub fn highlight_sigil(
    src: &str,
    dark_mode: bool,
    error_span: Option<Span>,
    hole_spans: &[Span],
    solved_hole_spans: &[Span],
) -> egui::text::LayoutJob {
    let mut job = egui::text::LayoutJob::default();
    let font_id = FontId::monospace(14.0);

    let fg = if dark_mode {
        Color32::from_rgb(228, 232, 240)
    } else {
        Color32::from_rgb(30, 34, 42)
    };
    let comment_col = if dark_mode {
        Color32::from_rgb(118, 140, 122)
    } else {
        Color32::from_rgb(90, 118, 94)
    };
    let kw_col = if dark_mode {
        Color32::from_rgb(198, 146, 255)
    } else {
        Color32::from_rgb(128, 48, 196)
    };
    let sort_col = if dark_mode {
        Color32::from_rgb(245, 194, 96)
    } else {
        Color32::from_rgb(176, 112, 12)
    };
    let prim_col = if dark_mode {
        Color32::from_rgb(92, 206, 212)
    } else {
        Color32::from_rgb(14, 124, 142)
    };
    let punct_col = if dark_mode {
        Color32::from_rgb(148, 160, 178)
    } else {
        Color32::from_rgb(100, 110, 128)
    };
    let wild_fg = if dark_mode {
        Color32::from_rgb(245, 200, 90)
    } else {
        Color32::from_rgb(166, 92, 0)
    };
    let unsolved_hole_fg = if dark_mode {
        Color32::from_rgb(255, 238, 175)
    } else {
        Color32::from_rgb(140, 65, 0)
    };
    let unsolved_hole_bg = if dark_mode {
        Color32::from_rgba_unmultiplied(235, 172, 48, 34)
    } else {
        Color32::from_rgba_unmultiplied(255, 196, 64, 48)
    };
    let solved_hole_fg = if dark_mode {
        Color32::from_rgb(140, 235, 175)
    } else {
        Color32::from_rgb(18, 128, 62)
    };
    let err_stroke = Stroke::new(1.5_f32, Color32::from_rgb(235, 80, 80));
    let hole_stroke = Stroke::new(1.5_f32, Color32::from_rgb(235, 172, 48));
    let solved_stroke = Stroke::new(1.5_f32, Color32::from_rgb(80, 195, 115));

    let toks = match lex(src) {
        Ok(t) => t,
        Err(lex_err) => {
            let err_sp = clamp_span(src, lex_err.span);
            let mut boundaries = vec![0, src.len()];
            if err_sp.start < err_sp.end {
                boundaries.push(err_sp.start);
                boundaries.push(err_sp.end);
            }
            boundaries.sort_unstable();
            boundaries.dedup();
            for win in boundaries.windows(2) {
                let (a, b) = (win[0], win[1]);
                if a == b {
                    continue;
                }
                let is_err = err_sp.start < err_sp.end && a >= err_sp.start && b <= err_sp.end;
                let mut fmt = TextFormat::simple(font_id.clone(), fg);
                if is_err {
                    fmt.underline = err_stroke;
                }
                job.append(&src[a..b], 0.0, fmt);
            }
            return job;
        }
    };

    let mut bounds = Vec::with_capacity(toks.len() * 2 + 12);
    bounds.push(0);
    bounds.push(src.len());
    for t in &toks {
        let sp = clamp_span(src, t.span);
        bounds.push(sp.start);
        bounds.push(sp.end);
    }
    if let Some(es) = error_span {
        let sp = clamp_span(src, es);
        bounds.push(sp.start);
        bounds.push(sp.end);
    }
    for hs in hole_spans {
        let sp = clamp_span(src, *hs);
        bounds.push(sp.start);
        bounds.push(sp.end);
    }
    for ss in solved_hole_spans {
        let sp = clamp_span(src, *ss);
        bounds.push(sp.start);
        bounds.push(sp.end);
    }
    bounds.sort_unstable();
    bounds.dedup();

    let mut tok_idx = 0usize;
    for win in bounds.windows(2) {
        let (a, b) = (win[0], win[1]);
        if a >= b {
            continue;
        }
        while tok_idx < toks.len() && toks[tok_idx].span.end <= a {
            tok_idx += 1;
        }
        let active_tok = toks
            .get(tok_idx)
            .filter(|t| t.span.start <= a && b <= t.span.end);

        let mut fmt = if let Some(t) = active_tok {
            match t.kind {
                TokKind::Def
                | TokKind::Rewrite
                | TokKind::Let
                | TokKind::In
                | TokKind::Fun
                | TokKind::And
                | TokKind::Or => TextFormat::simple(font_id.clone(), kw_col),
                TokKind::Star | TokKind::Type | TokKind::TypeLevel(_) => {
                    TextFormat::simple(font_id.clone(), sort_col)
                }
                TokKind::Void
                | TokKind::Absurd
                | TokKind::Unit
                | TokKind::UnitRect
                | TokKind::W
                | TokKind::Sup
                | TokKind::WRect
                | TokKind::Fst
                | TokKind::Snd
                | TokKind::SigRect
                | TokKind::Inl
                | TokKind::Inr
                | TokKind::EitherRect
                | TokKind::Quot
                | TokKind::QuotMk
                | TokKind::QuotLift
                | TokKind::QuotInd
                | TokKind::QuotSound => TextFormat::simple(font_id.clone(), prim_col),
                TokKind::Underscore => TextFormat::simple(font_id.clone(), wild_fg),
                TokKind::Arrow
                | TokKind::Backslash
                | TokKind::Dot
                | TokKind::FatArrow
                | TokKind::Colon
                | TokKind::Equals
                | TokKind::Semi
                | TokKind::Comma
                | TokKind::LParen
                | TokKind::RParen => TextFormat::simple(font_id.clone(), punct_col),
                TokKind::Ident => TextFormat::simple(font_id.clone(), fg),
            }
        } else if is_in_line_comment(src, a) {
            let mut f = TextFormat::simple(font_id.clone(), comment_col);
            f.italics = true;
            f
        } else {
            TextFormat::simple(font_id.clone(), fg)
        };

        if let Some(es) = error_span {
            let es = clamp_span(src, es);
            if a >= es.start && b <= es.end {
                fmt.underline = err_stroke;
            }
        }
        if solved_hole_spans.iter().any(|ss| {
            let ss = clamp_span(src, *ss);
            a >= ss.start && b <= ss.end
        }) {
            fmt.color = solved_hole_fg;
            fmt.underline = solved_stroke;
        }
        if hole_spans.iter().any(|hs| {
            let hs = clamp_span(src, *hs);
            a >= hs.start && b <= hs.end
        }) {
            fmt.color = unsolved_hole_fg;
            fmt.background = unsolved_hole_bg;
            fmt.underline = hole_stroke;
        }

        job.append(&src[a..b], 0.0, fmt);
    }

    job
}

fn clamp_span(src: &str, sp: Span) -> Span {
    let len = src.len();
    let mut start = sp.start.min(len);
    let mut end = sp.end.min(len);
    while start > 0 && !src.is_char_boundary(start) {
        start -= 1;
    }
    while end < len && !src.is_char_boundary(end) {
        end += 1;
    }
    Span::new(start, end.max(start))
}

fn is_in_line_comment(src: &str, offset: usize) -> bool {
    let before = &src[..offset.min(src.len())];
    let line_start = before.rfind('\n').map(|i| i + 1).unwrap_or(0);
    let line_prefix = &src[line_start..offset.min(src.len())];
    line_prefix.contains("--") || line_prefix.contains("//")
}
