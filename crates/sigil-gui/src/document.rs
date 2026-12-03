use std::path::PathBuf;
use sigil_neo::lexer::{lex, TokKind};
use sigil_neo::parser::{parse_item, parse_program, SItem};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ItemKind {
    Def,
    Rewrite,
}

#[derive(Debug, Clone)]
pub struct DocItem {
    pub id: u64,
    pub leading_trivia: String,
    pub section: Option<String>,
    pub source: String,
    pub cached_name: String,
    pub kind: ItemKind,
}

#[derive(Debug, Clone)]
pub struct ProjectDoc {
    pub path: Option<PathBuf>,
    pub items: Vec<DocItem>,
    pub trailing_trivia: String,
    pub dirty: bool,
    pub parse_recovery_error: Option<String>,
    next_id: u64,
}

impl ProjectDoc {
    pub fn empty() -> Self {
        Self {
            path: None,
            items: vec![DocItem {
                id: 1,
                leading_trivia: String::new(),
                section: None,
                source: "def main : Type = _;".to_string(),
                cached_name: "main".to_string(),
                kind: ItemKind::Def,
            }],
            trailing_trivia: "\n".to_string(),
            dirty: false,
            parse_recovery_error: None,
            next_id: 2,
        }
    }

    pub fn from_source(path: Option<PathBuf>, src: &str) -> Self {
        let toks = match lex(src) {
            Ok(t) => t,
            Err(e) => {
                return Self::recovery_doc(path, src, format!("lex error: {}", e.msg));
            }
        };
        let parsed = match parse_program(src) {
            Ok(items) => items,
            Err(e) => {
                return Self::recovery_doc(path, src, format!("parse error: {}", e.msg));
            }
        };

        let mut items = Vec::with_capacity(parsed.len());
        let mut cursor = 0usize;
        let mut tok_idx = 0usize;
        let mut next_id = 1u64;

        for idx in 0..parsed.len() {
            let item = &parsed[idx];
            let start = item.span().start;
            let mut end = item.span().end;
            let next_start = parsed
                .get(idx + 1)
                .map(|it| it.span().start)
                .unwrap_or(src.len());

            // Advance `tok_idx` through all tokens belonging to this item:
            // `parse_paren` returns the inner expr span without the closing `)`,
            // so `end` may stop before trailing `)` tokens and `;`. Since `lex`
            // omits comments/whitespace, every token before `next_start` belongs
            // to this item (stopping at the first `;` if present).
            while tok_idx < toks.len() && toks[tok_idx].span.end <= next_start {
                let tok = &toks[tok_idx];
                if tok.span.start >= start {
                    end = end.max(tok.span.end);
                    tok_idx += 1;
                    if tok.kind == TokKind::Semi {
                        break;
                    }
                } else {
                    tok_idx += 1;
                }
            }

            let leading_trivia = src[cursor..start].to_string();
            let source = src[start..end].to_string();
            let section = parse_section_marker(&leading_trivia);
            let kind = match item {
                SItem::Def(_) => ItemKind::Def,
                SItem::Rewrite { .. } => ItemKind::Rewrite,
            };
            let cached_name = item.name().to_string();
            items.push(DocItem {
                id: next_id,
                leading_trivia,
                section,
                source,
                cached_name,
                kind,
            });
            next_id += 1;
            cursor = end;
        }

        let trailing_trivia = src[cursor..].to_string();
        Self {
            path,
            items,
            trailing_trivia,
            dirty: false,
            parse_recovery_error: None,
            next_id,
        }
    }

    fn recovery_doc(path: Option<PathBuf>, src: &str, err: String) -> Self {
        Self {
            path,
            items: vec![DocItem {
                id: 1,
                leading_trivia: String::new(),
                section: None,
                source: src.to_string(),
                cached_name: "<unparsed>".to_string(),
                kind: ItemKind::Def,
            }],
            trailing_trivia: String::new(),
            dirty: false,
            parse_recovery_error: Some(err),
            next_id: 2,
        }
    }

    pub fn to_source(&self) -> String {
        let total_len: usize = self
            .items
            .iter()
            .map(|it| it.leading_trivia.len() + it.source.len())
            .sum::<usize>()
            + self.trailing_trivia.len();
        let mut out = String::with_capacity(total_len);
        for it in &self.items {
            out.push_str(&it.leading_trivia);
            out.push_str(&it.source);
        }
        out.push_str(&self.trailing_trivia);
        out
    }

    pub fn sources(&self) -> Vec<String> {
        self.items.iter().map(|it| it.source.clone()).collect()
    }

    pub fn update_source(&mut self, idx: usize, new_src: String) {
        let Some(it) = self.items.get_mut(idx) else {
            return;
        };
        it.source = new_src;
        if let Ok(parsed) = parse_item(&it.source) {
            it.cached_name = parsed.name().to_string();
            it.kind = match parsed {
                SItem::Def(_) => ItemKind::Def,
                SItem::Rewrite { .. } => ItemKind::Rewrite,
            };
        }
        self.parse_recovery_error = None;
        self.dirty = true;
    }

    pub fn insert_item(&mut self, idx: usize, kind: ItemKind) -> usize {
        let idx = idx.min(self.items.len());
        let id = self.next_id;
        self.next_id += 1;

        let (source, cached_name) = match kind {
            ItemKind::Def => {
                let mut cand = format!("def_{id}");
                let mut n = id;
                while self.items.iter().any(|it| it.cached_name == cand) {
                    n += 1;
                    cand = format!("def_{n}");
                }
                (format!("def {cand} : Type = _;"), cand)
            }
            ItemKind::Rewrite => {
                let target = idx
                    .checked_sub(1)
                    .and_then(|p| self.items.get(p))
                    .filter(|it| it.kind == ItemKind::Def)
                    .map(|it| it.cached_name.clone())
                    .unwrap_or_else(|| "theorem_name".to_string());
                (format!("rewrite {target};"), target)
            }
        };

        let leading_trivia = if idx == 0 {
            String::new()
        } else {
            "\n\n".to_string()
        };
        if idx == 0 && !self.items.is_empty() && self.items[0].leading_trivia.is_empty() {
            self.items[0].leading_trivia = "\n\n".to_string();
        }
        if self.items.is_empty() && self.trailing_trivia.is_empty() {
            self.trailing_trivia = "\n".to_string();
        }

        self.items.insert(
            idx,
            DocItem {
                id,
                leading_trivia,
                section: None,
                source,
                cached_name,
                kind,
            },
        );
        self.dirty = true;
        idx
    }

    pub fn delete_item(&mut self, idx: usize) -> Option<usize> {
        if idx >= self.items.len() {
            return None;
        }
        self.items.remove(idx);
        self.dirty = true;
        if self.items.is_empty() {
            None
        } else {
            Some(idx.min(self.items.len() - 1))
        }
    }

    pub fn move_item(&mut self, from: usize, to: usize) -> bool {
        if from >= self.items.len() || to >= self.items.len() || from == to {
            return false;
        }
        let mut item = self.items.remove(from);
        if to > 0 && item.leading_trivia.is_empty() {
            item.leading_trivia = "\n\n".to_string();
        }
        self.items.insert(to, item);
        for (i, it) in self.items.iter_mut().enumerate() {
            if i > 0 && it.leading_trivia.is_empty() {
                it.leading_trivia = "\n\n".to_string();
            }
        }
        self.dirty = true;
        true
    }

    pub fn set_section(&mut self, idx: usize, title: Option<String>) {
        let Some(it) = self.items.get_mut(idx) else {
            return;
        };
        let cleaned_title = title
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty());

        let kept_lines: Vec<String> = it
            .leading_trivia
            .lines()
            .filter(|line| extract_section_from_line(line).is_none())
            .map(|s| s.to_string())
            .collect();

        if let Some(ref sec) = cleaned_title {
            let marker = format!("-- @section {sec}");
            let mut rebuilt = String::new();
            for line in &kept_lines {
                rebuilt.push_str(line);
                rebuilt.push('\n');
            }
            if rebuilt.is_empty() && idx > 0 {
                rebuilt.push('\n');
            }
            rebuilt.push_str(&marker);
            rebuilt.push('\n');
            it.leading_trivia = rebuilt;
        } else {
            // Preserve trailing newline if trivia originally ended with one.
            let had_trailing_nl = it.leading_trivia.ends_with('\n');
            let mut rebuilt = kept_lines.join("\n");
            if had_trailing_nl && !rebuilt.is_empty() && !rebuilt.ends_with('\n') {
                rebuilt.push('\n');
            }
            if idx > 0 && rebuilt.is_empty() {
                rebuilt = "\n\n".to_string();
            }
            it.leading_trivia = rebuilt;
        }
        it.section = cleaned_title;
        self.dirty = true;
    }
}

fn extract_section_from_line(line: &str) -> Option<String> {
    let trimmed = line.trim();
    let rest = trimmed
        .strip_prefix("--")
        .or_else(|| trimmed.strip_prefix("//"))?
        .trim_start();
    let title = rest.strip_prefix("@section")?.trim();
    if title.is_empty() {
        None
    } else {
        Some(title.to_string())
    }
}

pub fn parse_section_marker(leading_trivia: &str) -> Option<String> {
    leading_trivia
        .lines()
        .filter_map(extract_section_from_line)
        .last()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lossless_roundtrip_examples() {
        let samples = [
            ("nat.sig", include_str!("../../../examples/nat.sig")),
            ("afsnat.sig", include_str!("../../../examples/afsnat.sig")),
            ("wmap.sig", include_str!("../../../examples/wmap.sig")),
            ("rewrite.sig", include_str!("../../../examples/rewrite.sig")),
            ("holes.sig", include_str!("../../../examples/holes.sig")),
            ("quot.sig", include_str!("../../../examples/quot.sig")),
        ];
        for (name, src) in samples {
            let doc = ProjectDoc::from_source(None, src);
            assert!(
                doc.parse_recovery_error.is_none(),
                "{name} unexpectedly failed parse: {:?}",
                doc.parse_recovery_error
            );
            assert_eq!(
                doc.to_source(),
                src,
                "round-trip mismatch for {name}"
            );
            for (idx, it) in doc.items.iter().enumerate() {
                assert!(
                    parse_item(&it.source).is_ok(),
                    "{name} item #{idx} ({}) failed parse_item: {:?}",
                    it.cached_name,
                    it.source
                );
            }
        }
    }

    #[test]
    fn section_markers_and_mutations() {
        let src = "-- @section Basics\ndef a : * = *;\n\n-- helper\ndef b : * = *;\n";
        let mut doc = ProjectDoc::from_source(None, src);
        assert_eq!(doc.items.len(), 2);
        assert_eq!(doc.items[0].section.as_deref(), Some("Basics"));
        assert_eq!(doc.items[1].section, None);
        assert_eq!(doc.to_source(), src);

        doc.set_section(1, Some("Helpers".to_string()));
        assert_eq!(doc.items[1].section.as_deref(), Some("Helpers"));
        assert!(doc.to_source().contains("-- @section Helpers"));

        let ins_idx = doc.insert_item(1, ItemKind::Def);
        assert_eq!(doc.items.len(), 3);
        assert_eq!(ins_idx, 1);
        assert!(parse_program(&doc.to_source()).is_ok());

        assert!(doc.move_item(0, 2));
        assert!(parse_program(&doc.to_source()).is_ok());

        let next = doc.delete_item(2);
        assert_eq!(next, Some(1));
        assert!(parse_program(&doc.to_source()).is_ok());
    }
}
