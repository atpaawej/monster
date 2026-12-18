use crate::diag::{Diagnostic, DiagnosticBag};
use crate::span::Span;
use crate::token::{Token, TokenKind};

struct Lexer<'a> {
    file_id: u32,
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    line: usize,
    col: usize,
    diags: DiagnosticBag,
}

impl<'a> Lexer<'a> {
    fn new_in_file(src: &'a str, file_id: u32) -> Self {
        Self {
            file_id,
            src,
            bytes: src.as_bytes(),
            pos: 0,
            line: 1,
            col: 1,
            diags: DiagnosticBag::new(),
        }
    }

    fn span_from(&self, start_pos: usize, start_line: usize, start_col: usize) -> Span {
        Span::new_in_file(
            self.file_id,
            start_pos,
            self.pos,
            start_line,
            start_col,
            self.line,
            self.col,
        )
    }

    fn is_eof(&self) -> bool {
        self.pos >= self.bytes.len()
    }

    fn peek_byte(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn peek_byte_at(&self, offset: usize) -> Option<u8> {
        self.bytes.get(self.pos + offset).copied()
    }

    fn peek_char(&self) -> Option<char> {
        if self.is_eof() {
            None
        } else {
            self.src[self.pos..].chars().next()
        }
    }

    fn advance_char(&mut self) -> Option<char> {
        let ch = self.peek_char()?;
        self.pos += ch.len_utf8();
        if ch == '\n' {
            self.line += 1;
            self.col = 1;
        } else {
            self.col += 1;
        }
        Some(ch)
    }

    fn advance_ascii(&mut self) -> u8 {
        let b = self.bytes[self.pos];
        self.pos += 1;
        if b == b'\n' {
            self.line += 1;
            self.col = 1;
        } else {
            self.col += 1;
        }
        b
    }

    fn tokenize_all(&mut self) -> Vec<Token> {
        let mut tokens = Vec::new();

        while !self.is_eof() {
            let start_pos = self.pos;
            let start_line = self.line;
            let start_col = self.col;

            let b = self.bytes[self.pos];
            match b {
                b' ' | b'\t' => {
                    self.advance_ascii();
                }
                b'\r' => {
                    self.advance_ascii();
                    if self.peek_byte() == Some(b'\n') {
                        self.advance_ascii();
                        tokens.push(Token {
                            kind: TokenKind::Newline,
                            span: Span::new_in_file(
                                self.file_id,
                                start_pos,
                                self.pos,
                                start_line,
                                start_col,
                                start_line,
                                start_col + 2,
                            ),
                        });
                    }
                }
                b'\n' => {
                    self.advance_ascii();
                    tokens.push(Token {
                        kind: TokenKind::Newline,
                        span: Span::new_in_file(
                            self.file_id,
                            start_pos,
                            self.pos,
                            start_line,
                            start_col,
                            start_line,
                            start_col + 1,
                        ),
                    });
                }
                b'/' if self.peek_byte_at(1) == Some(b'/') => {
                    self.skip_line_comment();
                }
                b'/' if self.peek_byte_at(1) == Some(b'*') => {
                    self.skip_block_comment(start_pos, start_line, start_col);
                }
                b'"' => {
                    let tok = self.lex_string(start_pos, start_line, start_col);
                    tokens.push(tok);
                }
                b'0'..=b'9' => {
                    let after_dot = tokens.last().is_some_and(|t| t.kind == TokenKind::Dot);
                    let tok = self.lex_number(start_pos, start_line, start_col, after_dot);
                    tokens.push(tok);
                }
                b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                    if self.bytes.get(self.pos) == Some(&b'f')
                        && self.bytes.get(self.pos + 1) == Some(&b'"')
                    {
                        let tok = self.lex_f_string(start_pos, start_line, start_col);
                        tokens.push(tok);
                    } else {
                        let tok = self.lex_ident_or_keyword(start_pos, start_line, start_col);
                        tokens.push(tok);
                    }
                }
                b'(' => {
                    self.advance_ascii();
                    tokens.push(self.make_token(
                        TokenKind::LParen,
                        start_pos,
                        start_line,
                        start_col,
                    ));
                }
                b')' => {
                    self.advance_ascii();
                    tokens.push(self.make_token(
                        TokenKind::RParen,
                        start_pos,
                        start_line,
                        start_col,
                    ));
                }
                b'#' if self.peek_byte_at(1) == Some(b'{') => {
                    self.advance_ascii();
                    self.advance_ascii();
                    tokens.push(self.make_token(
                        TokenKind::HashLBrace,
                        start_pos,
                        start_line,
                        start_col,
                    ));
                }
                b'{' => {
                    self.advance_ascii();
                    tokens.push(self.make_token(
                        TokenKind::LBrace,
                        start_pos,
                        start_line,
                        start_col,
                    ));
                }
                b'}' => {
                    self.advance_ascii();
                    tokens.push(self.make_token(
                        TokenKind::RBrace,
                        start_pos,
                        start_line,
                        start_col,
                    ));
                }
                b'[' => {
                    self.advance_ascii();
                    tokens.push(self.make_token(
                        TokenKind::LBracket,
                        start_pos,
                        start_line,
                        start_col,
                    ));
                }
                b']' => {
                    self.advance_ascii();
                    tokens.push(self.make_token(
                        TokenKind::RBracket,
                        start_pos,
                        start_line,
                        start_col,
                    ));
                }
                b',' => {
                    self.advance_ascii();
                    tokens.push(self.make_token(
                        TokenKind::Comma,
                        start_pos,
                        start_line,
                        start_col,
                    ));
                }
                b':' => {
                    self.advance_ascii();
                    tokens.push(self.make_token(
                        TokenKind::Colon,
                        start_pos,
                        start_line,
                        start_col,
                    ));
                }
                b'&' => {
                    self.advance_ascii();
                    tokens.push(self.make_token(
                        TokenKind::Amp,
                        start_pos,
                        start_line,
                        start_col,
                    ));
                }
                b'^' => {
                    self.advance_ascii();
                    tokens.push(self.make_token(
                        TokenKind::Caret,
                        start_pos,
                        start_line,
                        start_col,
                    ));
                }
                b'~' => {
                    self.advance_ascii();
                    tokens.push(self.make_token(
                        TokenKind::Tilde,
                        start_pos,
                        start_line,
                        start_col,
                    ));
                }
                b'|' => {
                    self.advance_ascii();
                    tokens.push(self.make_token(
                        TokenKind::Pipe,
                        start_pos,
                        start_line,
                        start_col,
                    ));
                }
                b'+' => {
                    self.advance_ascii();
                    tokens.push(self.make_token(
                        TokenKind::Plus,
                        start_pos,
                        start_line,
                        start_col,
                    ));
                }
                b'*' => {
                    self.advance_ascii();
                    tokens.push(self.make_token(
                        TokenKind::Star,
                        start_pos,
                        start_line,
                        start_col,
                    ));
                }
                b'/' => {
                    self.advance_ascii();
                    tokens.push(self.make_token(
                        TokenKind::Slash,
                        start_pos,
                        start_line,
                        start_col,
                    ));
                }
                b'%' => {
                    self.advance_ascii();
                    tokens.push(self.make_token(
                        TokenKind::Percent,
                        start_pos,
                        start_line,
                        start_col,
                    ));
                }
                b'-' => {
                    self.advance_ascii();
                    let kind = if self.peek_byte() == Some(b'>') {
                        self.advance_ascii();
                        TokenKind::Arrow
                    } else {
                        TokenKind::Minus
                    };
                    tokens.push(self.make_token(kind, start_pos, start_line, start_col));
                }
                b'=' => {
                    self.advance_ascii();
                    let kind = match self.peek_byte() {
                        Some(b'=') => {
                            self.advance_ascii();
                            TokenKind::EqEq
                        }
                        Some(b'>') => {
                            self.advance_ascii();
                            TokenKind::FatArrow
                        }
                        _ => TokenKind::Eq,
                    };
                    tokens.push(self.make_token(kind, start_pos, start_line, start_col));
                }
                b'!' => {
                    self.advance_ascii();
                    let kind = if self.peek_byte() == Some(b'=') {
                        self.advance_ascii();
                        TokenKind::BangEq
                    } else {
                        TokenKind::Bang
                    };
                    tokens.push(self.make_token(kind, start_pos, start_line, start_col));
                }
                b'<' => {
                    self.advance_ascii();
                    let kind = match self.peek_byte() {
                        Some(b'=') => {
                            self.advance_ascii();
                            TokenKind::LtEq
                        }
                        Some(b'<') => {
                            self.advance_ascii();
                            TokenKind::Shl
                        }
                        _ => TokenKind::Lt,
                    };
                    tokens.push(self.make_token(kind, start_pos, start_line, start_col));
                }
                b'>' => {
                    self.advance_ascii();
                    let kind = match self.peek_byte() {
                        Some(b'=') => {
                            self.advance_ascii();
                            TokenKind::GtEq
                        }
                        Some(b'>') => {
                            self.advance_ascii();
                            TokenKind::Shr
                        }
                        _ => TokenKind::Gt,
                    };
                    tokens.push(self.make_token(kind, start_pos, start_line, start_col));
                }
                b'?' => {
                    self.advance_ascii();
                    let kind = if self.peek_byte() == Some(b'?') {
                        self.advance_ascii();
                        TokenKind::QuestionQuestion
                    } else {
                        TokenKind::Question
                    };
                    tokens.push(self.make_token(kind, start_pos, start_line, start_col));
                }
                b'.' => {
                    self.advance_ascii();
                    let kind = if self.peek_byte() == Some(b'.') {
                        self.advance_ascii();
                        if self.peek_byte() == Some(b'=') {
                            self.advance_ascii();
                            TokenKind::DotDotEq
                        } else {
                            TokenKind::DotDot
                        }
                    } else {
                        TokenKind::Dot
                    };
                    tokens.push(self.make_token(kind, start_pos, start_line, start_col));
                }
                _ => {
                    let ch = self.advance_char().unwrap();
                    let span = self.span_from(start_pos, start_line, start_col);
                    self.diags.push(Diagnostic::error(
                        "E0001",
                        "invalid-char",
                        span,
                        format!("unexpected character `{}`", ch),
                    ));
                }
            }
        }

        tokens.push(Token {
            kind: TokenKind::Eof,
            span: self.span_from(self.pos, self.line, self.col),
        });

        tokens
    }

    fn make_token(
        &self,
        kind: TokenKind,
        start_pos: usize,
        start_line: usize,
        start_col: usize,
    ) -> Token {
        Token {
            kind,
            span: self.span_from(start_pos, start_line, start_col),
        }
    }

    fn skip_line_comment(&mut self) {
        self.advance_ascii(); // '/'
        self.advance_ascii(); // '/'
        while let Some(b) = self.peek_byte() {
            if b == b'\n' || b == b'\r' {
                break;
            }
            self.advance_char();
        }
    }

    fn skip_block_comment(&mut self, start_pos: usize, start_line: usize, start_col: usize) {
        self.advance_ascii(); // '/'
        self.advance_ascii(); // '*'
        let mut closed = false;
        while !self.is_eof() {
            if self.peek_byte() == Some(b'*') && self.peek_byte_at(1) == Some(b'/') {
                self.advance_ascii();
                self.advance_ascii();
                closed = true;
                break;
            }
            self.advance_char();
        }
        if !closed {
            let span = self.span_from(start_pos, start_line, start_col);
            self.diags.push(
                Diagnostic::error(
                    "E0002",
                    "unterminated-comment",
                    span,
                    "unterminated block comment",
                )
                .with_hint("add a closing `*/`"),
            );
        }
    }

    fn lex_string_escape(&mut self, out: &mut String) -> bool {
        let esc_pos = self.pos;
        let esc_line = self.line;
        let esc_col = self.col;
        self.advance_ascii(); // '\'
        match self.peek_char() {
            Some('n') => {
                self.advance_ascii();
                out.push('\n');
                true
            }
            Some('r') => {
                self.advance_ascii();
                out.push('\r');
                true
            }
            Some('t') => {
                self.advance_ascii();
                out.push('\t');
                true
            }
            Some('\\') => {
                self.advance_ascii();
                out.push('\\');
                true
            }
            Some('"') => {
                self.advance_ascii();
                out.push('"');
                true
            }
            Some('0') => {
                self.advance_ascii();
                out.push('\0');
                true
            }
            Some(other) if other != '\n' && other != '\r' => {
                self.advance_char();
                let span = self.span_from(esc_pos, esc_line, esc_col);
                self.diags.push(
                    Diagnostic::error(
                        "E0003",
                        "invalid-escape",
                        span,
                        format!("unknown escape sequence `\\{}`", other),
                    )
                    .with_hint("supported escapes are \\n, \\r, \\t, \\\\, \\\", \\0"),
                );
                out.push(other);
                true
            }
            _ => false,
        }
    }

    fn lex_string(&mut self, start_pos: usize, start_line: usize, start_col: usize) -> Token {
        self.advance_ascii(); // opening '"'
        let mut out = String::new();
        let mut terminated = false;

        while !self.is_eof() {
            let ch = self.peek_char().unwrap();
            match ch {
                '"' => {
                    self.advance_ascii();
                    terminated = true;
                    break;
                }
                '\n' | '\r' => {
                    break;
                }
                '\\' => {
                    if !self.lex_string_escape(&mut out) {
                        break;
                    }
                }
                _ => {
                    self.advance_char();
                    out.push(ch);
                }
            }
        }

        let span = self.span_from(start_pos, start_line, start_col);
        if !terminated {
            self.diags.push(
                Diagnostic::error(
                    "E0002",
                    "unterminated-string",
                    span,
                    "unterminated string literal",
                )
                .with_hint("add a closing `\"`"),
            );
        }

        Token {
            kind: TokenKind::StrLit(out),
            span,
        }
    }

    fn lex_f_string(&mut self, start_pos: usize, start_line: usize, start_col: usize) -> Token {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum Mode {
            ExprBrace,
            PlainStr,
            NestedFStr,
        }

        self.advance_ascii(); // 'f'
        self.advance_ascii(); // opening '"'
        let mut out = String::new();
        let mut terminated = false;
        let mut modes: Vec<Mode> = Vec::new();

        while !self.is_eof() {
            let ch = self.peek_char().unwrap();
            match modes.last().copied() {
                None => match ch {
                    '"' => {
                        self.advance_ascii();
                        terminated = true;
                        break;
                    }
                    '\n' | '\r' => break,
                    '{' => {
                        self.advance_ascii();
                        if self.peek_byte() == Some(b'{') {
                            self.advance_ascii();
                            out.push_str("{{");
                        } else {
                            out.push('{');
                            modes.push(Mode::ExprBrace);
                        }
                    }
                    '}' => {
                        self.advance_ascii();
                        if self.peek_byte() == Some(b'}') {
                            self.advance_ascii();
                            out.push_str("}}");
                        } else {
                            out.push('}');
                        }
                    }
                    '\\' => {
                        if !self.lex_string_escape(&mut out) {
                            break;
                        }
                    }
                    _ => {
                        self.advance_char();
                        out.push(ch);
                    }
                },
                Some(Mode::ExprBrace) => match ch {
                    '"' => {
                        self.advance_ascii();
                        out.push('"');
                        modes.push(Mode::PlainStr);
                    }
                    'f' if self.peek_byte_at(1) == Some(b'"')
                        && !out
                            .as_bytes()
                            .last()
                            .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_') =>
                    {
                        self.advance_ascii(); // 'f'
                        self.advance_ascii(); // '"'
                        out.push_str("f\"");
                        modes.push(Mode::NestedFStr);
                    }
                    '{' => {
                        self.advance_ascii();
                        out.push('{');
                        modes.push(Mode::ExprBrace);
                    }
                    '}' => {
                        self.advance_ascii();
                        out.push('}');
                        modes.pop();
                    }
                    '\n' | '\r' => break,
                    _ => {
                        self.advance_char();
                        out.push(ch);
                    }
                },
                Some(Mode::PlainStr) => match ch {
                    '"' => {
                        self.advance_ascii();
                        out.push('"');
                        modes.pop();
                    }
                    '\n' | '\r' => break,
                    '\\' => {
                        self.advance_ascii();
                        out.push('\\');
                        if let Some(next_ch) = self.peek_char() {
                            if next_ch != '\n' && next_ch != '\r' {
                                self.advance_char();
                                out.push(next_ch);
                            }
                        }
                    }
                    _ => {
                        self.advance_char();
                        out.push(ch);
                    }
                },
                Some(Mode::NestedFStr) => match ch {
                    '"' => {
                        self.advance_ascii();
                        out.push('"');
                        modes.pop();
                    }
                    '\n' | '\r' => break,
                    '{' => {
                        self.advance_ascii();
                        if self.peek_byte() == Some(b'{') {
                            self.advance_ascii();
                            out.push_str("{{");
                        } else {
                            out.push('{');
                            modes.push(Mode::ExprBrace);
                        }
                    }
                    '}' => {
                        self.advance_ascii();
                        if self.peek_byte() == Some(b'}') {
                            self.advance_ascii();
                            out.push_str("}}");
                        } else {
                            out.push('}');
                        }
                    }
                    '\\' => {
                        self.advance_ascii();
                        out.push('\\');
                        if let Some(next_ch) = self.peek_char() {
                            if next_ch != '\n' && next_ch != '\r' {
                                self.advance_char();
                                out.push(next_ch);
                            }
                        }
                    }
                    _ => {
                        self.advance_char();
                        out.push(ch);
                    }
                },
            }
        }

        let span = self.span_from(start_pos, start_line, start_col);
        if !terminated {
            self.diags.push(
                Diagnostic::error(
                    "E0002",
                    "unterminated-string",
                    span,
                    "unterminated f-string literal",
                )
                .with_hint("add a closing `\"`"),
            );
        }

        Token {
            kind: TokenKind::FStrLit(out),
            span,
        }
    }

    fn lex_number(
        &mut self,
        start_pos: usize,
        start_line: usize,
        start_col: usize,
        after_dot: bool,
    ) -> Token {
        let mut raw = String::new();
        while let Some(b) = self.peek_byte() {
            if b.is_ascii_digit() {
                self.advance_ascii();
                raw.push(b as char);
            } else if b == b'_' {
                self.advance_ascii();
            } else {
                break;
            }
        }

        let is_float = !after_dot
            && self.peek_byte() == Some(b'.')
            && self.peek_byte_at(1).is_some_and(|c| c.is_ascii_digit());

        if is_float {
            self.advance_ascii(); // '.'
            raw.push('.');
            while let Some(b) = self.peek_byte() {
                if b.is_ascii_digit() {
                    self.advance_ascii();
                    raw.push(b as char);
                } else if b == b'_' {
                    self.advance_ascii();
                } else {
                    break;
                }
            }
            let span = self.span_from(start_pos, start_line, start_col);
            let val = match raw.parse::<f64>() {
                Ok(v) if v.is_finite() => v,
                _ => {
                    self.diags.push(Diagnostic::error(
                        "E0004",
                        "invalid-number",
                        span,
                        format!("invalid float literal `{}`", &self.src[start_pos..self.pos]),
                    ));
                    0.0
                }
            };
            Token {
                kind: TokenKind::FloatLit(val),
                span,
            }
        } else {
            let span = self.span_from(start_pos, start_line, start_col);
            let val = match raw.parse::<i64>() {
                Ok(v) => v,
                Err(_) => {
                    self.diags.push(Diagnostic::error(
                        "E0004",
                        "invalid-number",
                        span,
                        format!(
                            "integer literal `{}` overflows 64-bit signed integer",
                            &self.src[start_pos..self.pos]
                        ),
                    ));
                    0
                }
            };
            Token {
                kind: TokenKind::IntLit(val),
                span,
            }
        }
    }

    fn lex_ident_or_keyword(
        &mut self,
        start_pos: usize,
        start_line: usize,
        start_col: usize,
    ) -> Token {
        while let Some(b) = self.peek_byte() {
            if b.is_ascii_alphanumeric() || b == b'_' {
                self.advance_ascii();
            } else {
                break;
            }
        }
        let text = &self.src[start_pos..self.pos];
        let kind = match text {
            "fn" => TokenKind::Fn,
            "let" => TokenKind::Let,
            "mut" => TokenKind::Mut,
            "type" => TokenKind::Type,
            "distinct" => TokenKind::Distinct,
            "where" => TokenKind::Where,
            "struct" => TokenKind::Struct,
            "enum" => TokenKind::Enum,
            "error" => TokenKind::Error,
            "if" => TokenKind::If,
            "else" => TokenKind::Else,
            "match" => TokenKind::Match,
            "for" => TokenKind::For,
            "in" => TokenKind::In,
            "while" => TokenKind::While,
            "loop" => TokenKind::Loop,
            "break" => TokenKind::Break,
            "continue" => TokenKind::Continue,
            "return" => TokenKind::Return,
            "fail" => TokenKind::Fail,
            "catch" => TokenKind::Catch,
            "uses" => TokenKind::Uses,
            "with" => TokenKind::With,
            "test" => TokenKind::Test,
            "requires" => TokenKind::Requires,
            "ensures" => TokenKind::Ensures,
            "true" => TokenKind::True,
            "false" => TokenKind::False,
            "and" => TokenKind::And,
            "or" => TokenKind::Or,
            "not" => TokenKind::Not,
            "as" => TokenKind::As,
            "import" => TokenKind::Import,
            "pub" => TokenKind::Pub,
            "impl" => TokenKind::Impl,
            "trait" => TokenKind::Trait,
            "self" => TokenKind::SelfKw,
            "scope" => TokenKind::Scope,
            "spawn" => TokenKind::Spawn,
            "extern" => TokenKind::Extern,
            _ => TokenKind::Ident(text.to_string()),
        };
        self.make_token(kind, start_pos, start_line, start_col)
    }
}

/// Tokenize Monster source code into a token stream and diagnostics.
pub fn tokenize(src: &str) -> (Vec<Token>, DiagnosticBag) {
    tokenize_in_file(src, 0)
}

/// Tokenize Monster source code for a specific `file_id` so cross-module spans stay distinct.
pub fn tokenize_in_file(src: &str, file_id: u32) -> (Vec<Token>, DiagnosticBag) {
    let mut lexer = Lexer::new_in_file(src, file_id);
    let tokens = lexer.tokenize_all();
    (tokens, lexer.diags)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(src: &str) -> Vec<TokenKind> {
        let (toks, diags) = tokenize(src);
        assert!(!diags.has_errors(), "unexpected diags: {:?}", diags.items);
        toks.into_iter().map(|t| t.kind).collect()
    }

    #[test]
    fn lex_keywords_and_idents() {
        let k = kinds(
            "fn let mut type distinct where struct enum error if else match for in while loop break continue return fail catch uses with test requires ensures true false and or not as import pub impl trait self scope spawn extern Self foo _ _bar1",
        );
        assert_eq!(
            k,
            vec![
                TokenKind::Fn,
                TokenKind::Let,
                TokenKind::Mut,
                TokenKind::Type,
                TokenKind::Distinct,
                TokenKind::Where,
                TokenKind::Struct,
                TokenKind::Enum,
                TokenKind::Error,
                TokenKind::If,
                TokenKind::Else,
                TokenKind::Match,
                TokenKind::For,
                TokenKind::In,
                TokenKind::While,
                TokenKind::Loop,
                TokenKind::Break,
                TokenKind::Continue,
                TokenKind::Return,
                TokenKind::Fail,
                TokenKind::Catch,
                TokenKind::Uses,
                TokenKind::With,
                TokenKind::Test,
                TokenKind::Requires,
                TokenKind::Ensures,
                TokenKind::True,
                TokenKind::False,
                TokenKind::And,
                TokenKind::Or,
                TokenKind::Not,
                TokenKind::As,
                TokenKind::Import,
                TokenKind::Pub,
                TokenKind::Impl,
                TokenKind::Trait,
                TokenKind::SelfKw,
                TokenKind::Scope,
                TokenKind::Spawn,
                TokenKind::Extern,
                TokenKind::Ident("Self".into()),
                TokenKind::Ident("foo".into()),
                TokenKind::Ident("_".into()),
                TokenKind::Ident("_bar1".into()),
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn lex_v03_extern_and_closures() {
        let k = kinds("extern \"c_abs\" fn abs(x: Int) -> Int\n|| 42\n|x, y| x + y");
        assert_eq!(
            k,
            vec![
                TokenKind::Extern,
                TokenKind::StrLit("c_abs".into()),
                TokenKind::Fn,
                TokenKind::Ident("abs".into()),
                TokenKind::LParen,
                TokenKind::Ident("x".into()),
                TokenKind::Colon,
                TokenKind::Ident("Int".into()),
                TokenKind::RParen,
                TokenKind::Arrow,
                TokenKind::Ident("Int".into()),
                TokenKind::Newline,
                TokenKind::Pipe,
                TokenKind::Pipe,
                TokenKind::IntLit(42),
                TokenKind::Newline,
                TokenKind::Pipe,
                TokenKind::Ident("x".into()),
                TokenKind::Comma,
                TokenKind::Ident("y".into()),
                TokenKind::Pipe,
                TokenKind::Ident("x".into()),
                TokenKind::Plus,
                TokenKind::Ident("y".into()),
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn lex_numbers_and_ranges() {
        let k = kinds("42 1_000_000 3.14 1_0.5_0 0..10 1..=65535 -7");
        assert_eq!(
            k,
            vec![
                TokenKind::IntLit(42),
                TokenKind::IntLit(1_000_000),
                TokenKind::FloatLit(3.14),
                TokenKind::FloatLit(10.50),
                TokenKind::IntLit(0),
                TokenKind::DotDot,
                TokenKind::IntLit(10),
                TokenKind::IntLit(1),
                TokenKind::DotDotEq,
                TokenKind::IntLit(65535),
                TokenKind::Minus,
                TokenKind::IntLit(7),
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn lex_operators_and_punctuation() {
        let k = kinds("() {} [] , : . .. ..= -> => ! ? ?? | + - * / % = == != < <= > >=");
        assert_eq!(
            k,
            vec![
                TokenKind::LParen,
                TokenKind::RParen,
                TokenKind::LBrace,
                TokenKind::RBrace,
                TokenKind::LBracket,
                TokenKind::RBracket,
                TokenKind::Comma,
                TokenKind::Colon,
                TokenKind::Dot,
                TokenKind::DotDot,
                TokenKind::DotDotEq,
                TokenKind::Arrow,
                TokenKind::FatArrow,
                TokenKind::Bang,
                TokenKind::Question,
                TokenKind::QuestionQuestion,
                TokenKind::Pipe,
                TokenKind::Plus,
                TokenKind::Minus,
                TokenKind::Star,
                TokenKind::Slash,
                TokenKind::Percent,
                TokenKind::Eq,
                TokenKind::EqEq,
                TokenKind::BangEq,
                TokenKind::Lt,
                TokenKind::LtEq,
                TokenKind::Gt,
                TokenKind::GtEq,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn lex_strings_with_escapes() {
        let k = kinds(r#""hello\n\r\t\\\"\0world""#);
        assert_eq!(
            k,
            vec![
                TokenKind::StrLit("hello\n\r\t\\\"\0world".to_string()),
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn lex_comments_and_newlines() {
        let src = "let a = 1 // line comment\n/* block\ncomment */ let b = 2\r\n";
        let k = kinds(src);
        assert_eq!(
            k,
            vec![
                TokenKind::Let,
                TokenKind::Ident("a".into()),
                TokenKind::Eq,
                TokenKind::IntLit(1),
                TokenKind::Newline,
                TokenKind::Let,
                TokenKind::Ident("b".into()),
                TokenKind::Eq,
                TokenKind::IntLit(2),
                TokenKind::Newline,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn lex_spans_are_accurate() {
        let (toks, diags) = tokenize("fn foo(\n    x: Int)");
        assert!(!diags.has_errors());
        assert_eq!(toks[0].span, Span::new(0, 2, 1, 1, 1, 3)); // fn
        assert_eq!(toks[1].span, Span::new(3, 6, 1, 4, 1, 7)); // foo
        assert_eq!(toks[4].span, Span::new(12, 13, 2, 5, 2, 6)); // x
    }

    #[test]
    fn lex_invalid_char_and_unterminated_errors() {
        let (_, d1) = tokenize("let x = @");
        assert!(d1.has_errors());
        assert_eq!(d1.items[0].code, "E0001");

        let (_, d2) = tokenize("let s = \"unterminated");
        assert!(d2.has_errors());
        assert_eq!(d2.items[0].code, "E0002");

        let (_, d3) = tokenize("/* unclosed");
        assert!(d3.has_errors());
        assert_eq!(d3.items[0].code, "E0002");

        let (_, d4) = tokenize("\"bad \\q escape\"");
        assert!(d4.has_errors());
        assert_eq!(d4.items[0].code, "E0003");
    }

    #[test]
    fn lex_f_strings() {
        let k = kinds(r#"f"hi {name}!" f"v={m["k"]}" f"esc\n\t\\\"{{x}}\"" foo"bar" f "baz""#);
        assert_eq!(
            k,
            vec![
                TokenKind::FStrLit("hi {name}!".to_string()),
                TokenKind::FStrLit("v={m[\"k\"]}".to_string()),
                TokenKind::FStrLit("esc\n\t\\\"{{x}}\"".to_string()),
                TokenKind::Ident("foo".to_string()),
                TokenKind::StrLit("bar".to_string()),
                TokenKind::Ident("f".to_string()),
                TokenKind::StrLit("baz".to_string()),
                TokenKind::Eof,
            ]
        );

        let k_nested = kinds(r#"f"outer {Point { x: 1 }.x} {f"in {len("ab")}"} ""#);
        assert_eq!(
            k_nested,
            vec![
                TokenKind::FStrLit("outer {Point { x: 1 }.x} {f\"in {len(\"ab\")}\"} ".to_string()),
                TokenKind::Eof,
            ]
        );

        let (_, d_unterm) = tokenize("f\"unclosed {x");
        assert!(d_unterm.has_errors());
        assert_eq!(d_unterm.items[0].code, "E0002");
    }

    #[test]
    fn lex_wave1_tokens_and_nested_tuple_index() {
        let k = kinds("t.0.1 #{} & ^ ~ << >>");
        assert_eq!(
            k,
            vec![
                TokenKind::Ident("t".into()),
                TokenKind::Dot,
                TokenKind::IntLit(0),
                TokenKind::Dot,
                TokenKind::IntLit(1),
                TokenKind::HashLBrace,
                TokenKind::RBrace,
                TokenKind::Amp,
                TokenKind::Caret,
                TokenKind::Tilde,
                TokenKind::Shl,
                TokenKind::Shr,
                TokenKind::Eof,
            ]
        );
    }
}
