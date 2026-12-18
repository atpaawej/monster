use crate::span::Span;

#[derive(Debug, Clone, PartialEq)]
pub enum TokenKind {
    // Identifiers & Literals
    Ident(String),
    IntLit(i64),
    FloatLit(f64),
    StrLit(String),
    FStrLit(String),

    // Keywords
    Fn,
    Let,
    Mut,
    Type,
    Distinct,
    Where,
    Struct,
    Enum,
    Error,
    If,
    Else,
    Match,
    For,
    In,
    While,
    Loop,
    Break,
    Continue,
    Return,
    Fail,
    Catch,
    Uses,
    With,
    Test,
    Requires,
    Ensures,
    True,
    False,
    And,
    Or,
    Not,
    As,
    Import,
    Pub,
    Impl,
    Trait,
    SelfKw,
    Scope,
    Spawn,
    Extern,

    // Delimiters & Punctuation
    LParen,
    RParen,
    LBrace,
    RBrace,
    HashLBrace,       // #{
    LBracket,
    RBracket,
    Comma,
    Colon,
    Dot,
    DotDot,
    DotDotEq,
    Arrow,            // ->
    FatArrow,         // =>
    Bang,             // !
    Question,         // ?
    QuestionQuestion, // ??
    Pipe,             // |

    // Operators
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Amp,              // &
    Caret,            // ^
    Tilde,            // ~
    Shl,              // <<
    Shr,              // >>
    Eq,
    EqEq,
    BangEq,
    Lt,
    LtEq,
    Gt,
    GtEq,

    Newline,
    Eof,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}
