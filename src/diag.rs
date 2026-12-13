use crate::span::Span;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
}

impl Severity {
    pub fn as_str(self) -> &'static str {
        match self {
            Severity::Error => "error",
            Severity::Warning => "warning",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub code: String,
    pub severity: Severity,
    pub rule: String,
    pub span: Span,
    pub message: String,
    pub hint: Option<String>,
    pub fix: Option<String>,
}

impl Diagnostic {
    pub fn error(
        code: impl Into<String>,
        rule: impl Into<String>,
        span: Span,
        message: impl Into<String>,
    ) -> Self {
        Self {
            code: code.into(),
            severity: Severity::Error,
            rule: rule.into(),
            span,
            message: message.into(),
            hint: None,
            fix: None,
        }
    }

    pub fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(hint.into());
        self
    }

    pub fn with_fix(mut self, fix: impl Into<String>) -> Self {
        self.fix = Some(fix.into());
        self
    }
}

#[derive(Debug, Clone, Default)]
pub struct DiagnosticBag {
    pub items: Vec<Diagnostic>,
}

impl DiagnosticBag {
    pub fn new() -> Self {
        Self { items: Vec::new() }
    }

    pub fn push(&mut self, diag: Diagnostic) {
        self.items.push(diag);
    }

    pub fn extend(&mut self, other: DiagnosticBag) {
        self.items.extend(other.items);
    }

    pub fn has_errors(&self) -> bool {
        self.items.iter().any(|d| d.severity == Severity::Error)
    }

    pub fn to_human(&self, file: &str, src: &str) -> String {
        let lines: Vec<&str> = src.lines().collect();
        let mut out = String::new();
        for d in &self.items {
            out.push_str(&format!(
                "{}[{}]: {} ({}:{}:{})\n",
                d.severity.as_str(),
                d.code,
                d.message,
                file,
                d.span.line,
                d.span.col
            ));
            if d.span.line > 0 && d.span.line <= lines.len() {
                let line_str = lines[d.span.line - 1];
                out.push_str(&format!("  {} | {}\n", d.span.line, line_str));
                let pad = " ".repeat(d.span.col.saturating_sub(1));
                let width = d
                    .span
                    .end_col
                    .saturating_sub(d.span.col)
                    .max(1)
                    .min(line_str.len().saturating_sub(d.span.col.saturating_sub(1)).max(1));
                let carets = "^".repeat(width);
                let gutter = " ".repeat(d.span.line.to_string().len());
                out.push_str(&format!("  {} | {}{}\n", gutter, pad, carets));
            }
            if let Some(hint) = &d.hint {
                out.push_str(&format!("  hint: {}\n", hint));
            }
            if let Some(fix) = &d.fix {
                out.push_str(&format!("  fix:  {}\n", fix));
            }
        }
        out
    }

    pub fn to_json(&self, file: &str) -> String {
        let ok = !self.has_errors();
        let mut out = String::new();
        out.push_str("{\n");
        out.push_str(&format!("  \"ok\": {},\n", ok));
        out.push_str(&format!("  \"file\": \"{}\",\n", json_escape(file)));
        out.push_str("  \"diagnostics\": [\n");
        for (i, d) in self.items.iter().enumerate() {
            out.push_str("    {\n");
            out.push_str(&format!("      \"code\": \"{}\",\n", json_escape(&d.code)));
            out.push_str(&format!(
                "      \"severity\": \"{}\",\n",
                d.severity.as_str()
            ));
            out.push_str(&format!("      \"rule\": \"{}\",\n", json_escape(&d.rule)));
            out.push_str(&format!("      \"line\": {},\n", d.span.line));
            out.push_str(&format!("      \"col\": {},\n", d.span.col));
            out.push_str(&format!("      \"end_line\": {},\n", d.span.end_line));
            out.push_str(&format!("      \"end_col\": {},\n", d.span.end_col));
            out.push_str(&format!(
                "      \"message\": \"{}\",\n",
                json_escape(&d.message)
            ));
            match &d.hint {
                Some(h) => out.push_str(&format!("      \"hint\": \"{}\",\n", json_escape(h))),
                None => out.push_str("      \"hint\": null,\n"),
            }
            match &d.fix {
                Some(f) => out.push_str(&format!("      \"fix\": \"{}\"\n", json_escape(f))),
                None => out.push_str("      \"fix\": null\n"),
            }
            if i + 1 < self.items.len() {
                out.push_str("    },\n");
            } else {
                out.push_str("    }\n");
            }
        }
        out.push_str("  ]\n");
        out.push_str("}\n");
        out
    }
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out
}
