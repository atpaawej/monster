use crate::ast::*;
use crate::diag::{Diagnostic, DiagnosticBag};
use crate::span::Span;
use crate::token::{Token, TokenKind};

struct Parser<'a> {
    tokens: &'a [Token],
    pos: usize,
    no_struct_lit: bool,
    diags: DiagnosticBag,
}

impl<'a> Parser<'a> {
    fn new(tokens: &'a [Token]) -> Self {
        Self {
            tokens,
            pos: 0,
            no_struct_lit: false,
            diags: DiagnosticBag::new(),
        }
    }

    fn current(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| self.tokens.last().expect("token stream has Eof"))
    }

    fn current_kind(&self) -> &TokenKind {
        &self.current().kind
    }

    fn current_span(&self) -> Span {
        self.current().span
    }

    fn prev_span(&self) -> Span {
        if self.pos > 0 {
            self.tokens[self.pos - 1].span
        } else {
            self.current_span()
        }
    }

    fn is_eof(&self) -> bool {
        matches!(self.current_kind(), TokenKind::Eof)
    }

    fn peek_at(&self, offset: usize) -> &Token {
        let idx = self.pos + offset;
        self.tokens
            .get(idx)
            .unwrap_or_else(|| self.tokens.last().expect("token stream has Eof"))
    }

    fn peek_next_is(&self, kind: TokenKind) -> bool {
        self.peek_at(1).kind == kind
    }

    fn peek_non_newline_kind(&self) -> &TokenKind {
        let mut idx = self.pos;
        while let Some(tok) = self.tokens.get(idx) {
            if tok.kind != TokenKind::Newline {
                return &tok.kind;
            }
            idx += 1;
        }
        &TokenKind::Eof
    }

    fn peek_non_newline_is(&self, kind: TokenKind) -> bool {
        *self.peek_non_newline_kind() == kind
    }

    fn check(&self, kind: TokenKind) -> bool {
        *self.current_kind() == kind
    }

    fn advance(&mut self) -> &Token {
        let idx = self.pos;
        if !self.is_eof() {
            self.pos += 1;
        }
        self.tokens
            .get(idx)
            .unwrap_or_else(|| self.tokens.last().expect("token stream has Eof"))
    }

    fn skip_newlines(&mut self) {
        while matches!(self.current_kind(), TokenKind::Newline) {
            self.advance();
        }
    }

    fn expect(&mut self, expected: TokenKind, msg: &str) -> Result<Span, ()> {
        if *self.current_kind() == expected {
            let span = self.current_span();
            self.advance();
            Ok(span)
        } else {
            self.error_here("E0101", "unexpected-token", msg);
            Err(())
        }
    }

    fn expect_ident(&mut self, what: &str) -> Result<(String, Span), ()> {
        match self.current_kind().clone() {
            TokenKind::Ident(name) => {
                let span = self.current_span();
                self.advance();
                Ok((name, span))
            }
            _ => {
                self.error_here("E0101", "expected-ident", &format!("expected {}", what));
                Err(())
            }
        }
    }

    fn error_here(&mut self, code: &str, rule: &str, msg: &str) {
        let span = self.current_span();
        let found = token_desc(self.current_kind());
        self.diags.push(Diagnostic::error(
            code,
            rule,
            span,
            format!("{}, found {}", msg, found),
        ));
    }

    fn sync_top_level(&mut self) {
        while !self.is_eof() {
            if matches!(
                self.current_kind(),
                TokenKind::Pub
                    | TokenKind::Import
                    | TokenKind::Trait
                    | TokenKind::Impl
                    | TokenKind::Fn
                    | TokenKind::Extern
                    | TokenKind::Struct
                    | TokenKind::Enum
                    | TokenKind::Error
                    | TokenKind::Type
                    | TokenKind::Test
            ) {
                break;
            }
            self.advance();
        }
    }

    fn sync_stmt(&mut self) {
        while !self.is_eof() {
            if matches!(self.current_kind(), TokenKind::Newline | TokenKind::RBrace) {
                break;
            }
            self.advance();
        }
    }

    fn parse_program(&mut self) -> Program {
        let mut items = Vec::new();
        loop {
            self.skip_newlines();
            if self.is_eof() {
                break;
            }
            match self.parse_item() {
                Ok(item) => items.push(item),
                Err(()) => {
                    self.advance();
                    self.sync_top_level();
                }
            }
        }
        Program { items }
    }

    fn parse_item(&mut self) -> Result<Item, ()> {
        let pub_span = if self.check(TokenKind::Pub) {
            let sp = self.current_span();
            self.advance();
            self.skip_newlines();
            Some(sp)
        } else {
            None
        };

        match self.current_kind() {
            TokenKind::Type => Ok(Item::TypeAlias(self.parse_type_alias(pub_span)?)),
            TokenKind::Struct => Ok(Item::Struct(self.parse_struct(pub_span)?)),
            TokenKind::Enum => Ok(Item::Enum(self.parse_enum(pub_span)?)),
            TokenKind::Error => Ok(Item::ErrorDecl(self.parse_error_decl(pub_span)?)),
            TokenKind::Trait => Ok(Item::Trait(self.parse_trait(pub_span)?)),
            TokenKind::Fn => Ok(Item::Fn(self.parse_fn(pub_span)?)),
            TokenKind::Extern => Ok(Item::ExternFn(self.parse_extern_fn(pub_span)?)),
            TokenKind::Import if pub_span.is_none() => Ok(Item::Import(self.parse_import()?)),
            TokenKind::Impl if pub_span.is_none() => Ok(Item::Impl(self.parse_impl()?)),
            TokenKind::Test if pub_span.is_none() => Ok(Item::Test(self.parse_test()?)),
            _ => {
                if pub_span.is_some() {
                    self.error_here(
                        "E0100",
                        "expected-item",
                        "expected `fn`, `extern`, `struct`, `enum`, `error`, `trait`, or `type` after `pub`",
                    );
                } else {
                    self.error_here(
                        "E0100",
                        "expected-item",
                        "expected top-level declaration (`import`, `pub`, `fn`, `extern`, `struct`, `enum`, `error`, `trait`, `impl`, `type`, or `test`)",
                    );
                }
                Err(())
            }
        }
    }

    fn parse_import(&mut self) -> Result<ImportDecl, ()> {
        let start = self.expect(TokenKind::Import, "expected `import`")?;
        let (path, pspan) = match self.current_kind().clone() {
            TokenKind::StrLit(s) => {
                let sp = self.current_span();
                self.advance();
                (s, sp)
            }
            _ => {
                self.error_here(
                    "E0101",
                    "expected-string",
                    "expected module path string literal after `import`",
                );
                return Err(());
            }
        };

        let mut end = pspan;
        let alias = if self.check(TokenKind::As) {
            self.advance();
            let (name, aspan) = self.expect_ident("import alias")?;
            end = aspan;
            Some(name)
        } else {
            None
        };

        Ok(ImportDecl {
            path,
            alias,
            span: start.merge(end),
        })
    }

    fn parse_optional_type_params(&mut self) -> Result<Vec<TypeParam>, ()> {
        if !self.check(TokenKind::LBracket) {
            return Ok(Vec::new());
        }
        self.advance();
        let mut params = Vec::new();
        loop {
            self.skip_newlines();
            if self.check(TokenKind::RBracket) {
                self.advance();
                return Ok(params);
            }
            if self.is_eof() {
                self.error_here(
                    "E0101",
                    "unclosed-bracket",
                    "expected `]` in type parameter list",
                );
                return Err(());
            }

            let (name, start) = self.expect_ident("type parameter name")?;
            let mut end = start;
            let bound = if self.check(TokenKind::Colon) {
                self.advance();
                self.skip_newlines();
                let (b, bspan) = self.expect_ident("trait bound name")?;
                end = bspan;
                Some(b)
            } else {
                None
            };
            params.push(TypeParam {
                name,
                bound,
                span: start.merge(end),
            });

            self.skip_newlines();
            if self.check(TokenKind::Comma) {
                self.advance();
            } else if !self.check(TokenKind::RBracket) {
                self.error_here(
                    "E0101",
                    "unexpected-token",
                    "expected `,` or `]` in type parameter list",
                );
                return Err(());
            }
        }
    }

    fn parse_type_alias(&mut self, pub_span: Option<Span>) -> Result<TypeAliasDecl, ()> {
        let kw_span = self.expect(TokenKind::Type, "expected `type`")?;
        let start = pub_span.unwrap_or(kw_span);
        let (name, _) = self.expect_ident("type alias name")?;
        self.expect(TokenKind::Eq, "expected `=`")?;
        self.skip_newlines();

        let distinct = if self.check(TokenKind::Distinct) {
            self.advance();
            true
        } else {
            false
        };

        let base = self.parse_type()?;
        let mut end = base.span();

        let refinement = if self.check(TokenKind::Where) {
            self.advance();
            let r = self.parse_refinement()?;
            end = refinement_span(&r);
            Some(r)
        } else {
            None
        };

        Ok(TypeAliasDecl {
            is_pub: pub_span.is_some(),
            name,
            distinct,
            base,
            refinement,
            span: start.merge(end),
        })
    }

    fn parse_signed_int(&mut self, what: &str) -> Result<(i64, Span), ()> {
        if self.check(TokenKind::Minus) {
            let minus_span = self.current_span();
            self.advance();
            match self.current_kind().clone() {
                TokenKind::IntLit(n) => {
                    let int_span = self.current_span();
                    self.advance();
                    Ok((n.checked_neg().unwrap_or(i64::MIN), minus_span.merge(int_span)))
                }
                _ => {
                    self.error_here(
                        "E0103",
                        "invalid-refinement",
                        &format!("expected integer literal after `-` in {}", what),
                    );
                    Err(())
                }
            }
        } else if let TokenKind::IntLit(n) = self.current_kind().clone() {
            let span = self.current_span();
            self.advance();
            Ok((n, span))
        } else {
            self.error_here(
                "E0103",
                "invalid-refinement",
                &format!("expected integer literal in {}", what),
            );
            Err(())
        }
    }

    fn parse_refinement(&mut self) -> Result<Refinement, ()> {
        match self.current_kind().clone() {
            TokenKind::Ident(ref name) if name == "it" || name == "len" => {
                let target = if name == "it" {
                    RefineTarget::It
                } else {
                    RefineTarget::Len
                };
                let start = self.current_span();
                self.advance();

                let op = match self.current_kind() {
                    TokenKind::EqEq => BinOp::Eq,
                    TokenKind::BangEq => BinOp::Neq,
                    TokenKind::Lt => BinOp::Lt,
                    TokenKind::LtEq => BinOp::Lte,
                    TokenKind::Gt => BinOp::Gt,
                    TokenKind::GtEq => BinOp::Gte,
                    _ => {
                        self.error_here(
                            "E0103",
                            "invalid-refinement",
                            "expected comparison operator (`==`, `!=`, `<`, `<=`, `>`, `>=`)",
                        );
                        return Err(());
                    }
                };
                self.advance();

                let (value, end) = self.parse_signed_int("refinement predicate")?;
                Ok(Refinement::Predicate {
                    target,
                    op,
                    value,
                    span: start.merge(end),
                })
            }
            TokenKind::IntLit(_) | TokenKind::Minus => {
                let (min, start) = self.parse_signed_int("range refinement")?;
                let inclusive = match self.current_kind() {
                    TokenKind::DotDot => {
                        self.advance();
                        false
                    }
                    TokenKind::DotDotEq => {
                        self.advance();
                        true
                    }
                    _ => {
                        self.error_here(
                            "E0103",
                            "invalid-refinement",
                            "expected `..` or `..=` in range refinement",
                        );
                        return Err(());
                    }
                };
                let (max, end) = self.parse_signed_int("range refinement")?;
                Ok(Refinement::Range {
                    min,
                    max,
                    inclusive,
                    span: start.merge(end),
                })
            }
            _ => {
                self.error_here(
                    "E0103",
                    "invalid-refinement",
                    "expected range (`min..max`) or predicate (`it` / `len` comparison)",
                );
                Err(())
            }
        }
    }

    fn parse_struct(&mut self, pub_span: Option<Span>) -> Result<StructDecl, ()> {
        let kw_span = self.expect(TokenKind::Struct, "expected `struct`")?;
        let start = pub_span.unwrap_or(kw_span);
        let (name, _) = self.expect_ident("struct name")?;
        let type_params = self.parse_optional_type_params()?;
        self.skip_newlines();
        self.expect(TokenKind::LBrace, "expected `{`")?;

        let mut fields = Vec::new();
        loop {
            self.skip_newlines();
            if self.check(TokenKind::RBrace) {
                break;
            }
            if self.is_eof() {
                self.error_here("E0101", "unclosed-brace", "expected `}` to close struct");
                return Err(());
            }

            let (fname, fstart) = self.expect_ident("field name")?;
            self.expect(TokenKind::Colon, "expected `:` after field name")?;
            let ty = self.parse_type()?;
            let fspan = fstart.merge(ty.span());
            fields.push(Field {
                name: fname,
                ty,
                span: fspan,
            });

            self.consume_member_sep("struct")?;
        }

        let end = self.expect(TokenKind::RBrace, "expected `}`")?;
        Ok(StructDecl {
            is_pub: pub_span.is_some(),
            name,
            type_params,
            fields,
            span: start.merge(end),
        })
    }

    fn parse_enum(&mut self, pub_span: Option<Span>) -> Result<EnumDecl, ()> {
        let kw_span = self.expect(TokenKind::Enum, "expected `enum`")?;
        let start = pub_span.unwrap_or(kw_span);
        let (name, _) = self.expect_ident("enum name")?;
        let type_params = self.parse_optional_type_params()?;
        let (variants, end) = self.parse_variant_block("enum")?;
        Ok(EnumDecl {
            is_pub: pub_span.is_some(),
            name,
            type_params,
            variants,
            span: start.merge(end),
        })
    }

    fn parse_error_decl(&mut self, pub_span: Option<Span>) -> Result<ErrorDecl, ()> {
        let kw_span = self.expect(TokenKind::Error, "expected `error`")?;
        let start = pub_span.unwrap_or(kw_span);
        let (name, _) = self.expect_ident("error name")?;
        let (variants, end) = self.parse_variant_block("error")?;
        Ok(ErrorDecl {
            is_pub: pub_span.is_some(),
            name,
            variants,
            span: start.merge(end),
        })
    }

    fn parse_variant_block(&mut self, kind_name: &str) -> Result<(Vec<Variant>, Span), ()> {
        self.skip_newlines();
        self.expect(TokenKind::LBrace, "expected `{`")?;

        let mut variants = Vec::new();
        loop {
            self.skip_newlines();
            if self.check(TokenKind::RBrace) {
                break;
            }
            if self.is_eof() {
                self.error_here(
                    "E0101",
                    "unclosed-brace",
                    &format!("expected `}}` to close {}", kind_name),
                );
                return Err(());
            }

            let (vname, vstart) = self.expect_ident("variant name")?;
            let mut vend = vstart;
            let mut fields = Vec::new();

            if self.check(TokenKind::LParen) {
                self.advance();
                let mut idx = 0usize;
                loop {
                    self.skip_newlines();
                    if self.check(TokenKind::RParen) {
                        vend = self.current_span();
                        self.advance();
                        break;
                    }
                    if self.is_eof() {
                        self.error_here("E0101", "unclosed-paren", "expected `)` in variant");
                        return Err(());
                    }

                    let is_named = matches!(self.current_kind(), TokenKind::Ident(_))
                        && self.peek_next_is(TokenKind::Colon);
                    if is_named {
                        let (fname, fstart) = self.expect_ident("field name")?;
                        self.expect(TokenKind::Colon, "expected `:`")?;
                        self.skip_newlines();
                        let ty = self.parse_type()?;
                        let fspan = fstart.merge(ty.span());
                        fields.push(Field {
                            name: fname,
                            ty,
                            span: fspan,
                        });
                    } else {
                        let ty = self.parse_type()?;
                        let fspan = ty.span();
                        fields.push(Field {
                            name: format!("_{}", idx),
                            ty,
                            span: fspan,
                        });
                    }
                    idx += 1;

                    self.skip_newlines();
                    if self.check(TokenKind::Comma) {
                        self.advance();
                    } else if !self.check(TokenKind::RParen) {
                        self.error_here(
                            "E0101",
                            "unexpected-token",
                            "expected `,` or `)` in variant fields",
                        );
                        return Err(());
                    }
                }
            }

            variants.push(Variant {
                name: vname,
                fields,
                span: vstart.merge(vend),
            });

            self.consume_member_sep(kind_name)?;
        }

        let end = self.expect(TokenKind::RBrace, "expected `}`")?;
        Ok((variants, end))
    }

    fn consume_member_sep(&mut self, container: &str) -> Result<(), ()> {
        if self.check(TokenKind::Comma) {
            self.advance();
            self.skip_newlines();
            Ok(())
        } else if self.check(TokenKind::Newline) {
            self.skip_newlines();
            Ok(())
        } else if self.check(TokenKind::RBrace) {
            Ok(())
        } else {
            self.error_here(
                "E0101",
                "unexpected-token",
                &format!("expected newline, `,`, or `}}` in {}", container),
            );
            Err(())
        }
    }

    fn parse_trait(&mut self, pub_span: Option<Span>) -> Result<TraitDecl, ()> {
        let kw_span = self.expect(TokenKind::Trait, "expected `trait`")?;
        let start = pub_span.unwrap_or(kw_span);
        let (name, _) = self.expect_ident("trait name")?;
        self.skip_newlines();
        self.expect(TokenKind::LBrace, "expected `{`")?;

        let mut methods = Vec::new();
        loop {
            self.skip_newlines();
            if self.check(TokenKind::RBrace) {
                break;
            }
            if self.is_eof() {
                self.error_here("E0101", "unclosed-brace", "expected `}` to close trait");
                return Err(());
            }

            let mstart = self.expect(TokenKind::Fn, "expected `fn` in trait")?;
            let (mname, _) = self.expect_ident("method name")?;
            let params = self.parse_param_list()?;
            let (ret_type, err_type, uses) = self.parse_fn_sig_tail()?;
            let mend = self.prev_span();
            methods.push(TraitMethod {
                name: mname,
                params,
                ret_type,
                err_type,
                uses,
                span: mstart.merge(mend),
            });

            self.consume_member_sep("trait")?;
        }

        let end = self.expect(TokenKind::RBrace, "expected `}`")?;
        Ok(TraitDecl {
            is_pub: pub_span.is_some(),
            name,
            methods,
            span: start.merge(end),
        })
    }

    fn parse_impl(&mut self) -> Result<ImplDecl, ()> {
        let start = self.expect(TokenKind::Impl, "expected `impl`")?;
        let type_params = self.parse_optional_type_params()?;
        self.skip_newlines();

        let first_ty = self.parse_type()?;
        let (trait_name, target) = if self.check(TokenKind::For) {
            let tname = match first_ty {
                TypeExpr::Named { name, args, .. } if args.is_empty() => name,
                _ => {
                    self.error_here(
                        "E0101",
                        "invalid-trait-name",
                        "expected trait name without type arguments before `for`",
                    );
                    return Err(());
                }
            };
            self.advance(); // for
            self.skip_newlines();
            let target = self.parse_type()?;
            (Some(tname), target)
        } else {
            (None, first_ty)
        };

        self.skip_newlines();
        self.expect(TokenKind::LBrace, "expected `{`")?;

        let mut methods = Vec::new();
        loop {
            self.skip_newlines();
            if self.check(TokenKind::RBrace) {
                break;
            }
            if self.is_eof() {
                self.error_here("E0101", "unclosed-brace", "expected `}` to close `impl`");
                return Err(());
            }
            let pub_span = if self.check(TokenKind::Pub) {
                let sp = self.current_span();
                self.advance();
                self.skip_newlines();
                Some(sp)
            } else {
                None
            };
            methods.push(self.parse_fn(pub_span)?);
        }

        let end = self.expect(TokenKind::RBrace, "expected `}`")?;
        Ok(ImplDecl {
            type_params,
            trait_name,
            target,
            methods,
            span: start.merge(end),
        })
    }

    fn parse_param_list(&mut self) -> Result<Vec<Param>, ()> {
        self.expect(TokenKind::LParen, "expected `(`")?;
        let mut params = Vec::new();
        loop {
            self.skip_newlines();
            if self.check(TokenKind::RParen) {
                self.advance();
                return Ok(params);
            }
            if self.is_eof() {
                self.error_here("E0101", "unclosed-paren", "expected `)` in parameter list");
                return Err(());
            }

            if self.check(TokenKind::SelfKw) {
                let span = self.current_span();
                self.advance();
                params.push(Param {
                    name: "self".to_string(),
                    is_mut: false,
                    ty: TypeExpr::Named {
                        name: "Self".to_string(),
                        args: Vec::new(),
                        span,
                    },
                    span,
                });
            } else if self.check(TokenKind::Mut) {
                let mspan = self.current_span();
                self.advance();
                self.skip_newlines();
                if self.check(TokenKind::SelfKw) {
                    let sspan = self.current_span();
                    self.advance();
                    let span = mspan.merge(sspan);
                    params.push(Param {
                        name: "self".to_string(),
                        is_mut: true,
                        ty: TypeExpr::Named {
                            name: "Self".to_string(),
                            args: Vec::new(),
                            span,
                        },
                        span,
                    });
                } else {
                    let (pname, _) = self.expect_ident("parameter name")?;
                    self.expect(TokenKind::Colon, "expected `:` after parameter name")?;
                    self.skip_newlines();
                    let ty = self.parse_type()?;
                    let pspan = mspan.merge(ty.span());
                    params.push(Param {
                        name: pname,
                        is_mut: true,
                        ty,
                        span: pspan,
                    });
                }
            } else {
                let (pname, pstart) = self.expect_ident("parameter name")?;
                self.expect(TokenKind::Colon, "expected `:` after parameter name")?;
                self.skip_newlines();
                let ty = self.parse_type()?;
                let pspan = pstart.merge(ty.span());
                params.push(Param {
                    name: pname,
                    is_mut: false,
                    ty,
                    span: pspan,
                });
            }

            self.skip_newlines();
            if self.check(TokenKind::Comma) {
                self.advance();
            } else if !self.check(TokenKind::RParen) {
                self.error_here(
                    "E0101",
                    "unexpected-token",
                    "expected `,` or `)` in parameter list",
                );
                return Err(());
            }
        }
    }

    fn parse_fn_sig_tail(
        &mut self,
    ) -> Result<(Option<TypeExpr>, Option<TypeExpr>, Vec<String>), ()> {
        let ret_type = if self.peek_non_newline_is(TokenKind::Arrow) {
            self.skip_newlines();
            self.advance(); // ->
            Some(self.parse_type()?)
        } else {
            None
        };

        let err_type = if self.peek_non_newline_is(TokenKind::Bang) {
            self.skip_newlines();
            self.advance(); // !
            Some(self.parse_type()?)
        } else {
            None
        };

        let mut uses = Vec::new();
        if self.peek_non_newline_is(TokenKind::Uses) {
            self.skip_newlines();
            self.advance(); // uses
            self.expect(TokenKind::LParen, "expected `(` after `uses`")?;
            loop {
                self.skip_newlines();
                if self.check(TokenKind::RParen) {
                    self.advance();
                    break;
                }
                if self.is_eof() {
                    self.error_here("E0101", "unclosed-paren", "expected `)` after capabilities");
                    return Err(());
                }
                let (cap, _) = self.expect_ident("capability name")?;
                uses.push(cap);
                self.skip_newlines();
                if self.check(TokenKind::Comma) {
                    self.advance();
                } else if !self.check(TokenKind::RParen) {
                    self.error_here(
                        "E0101",
                        "unexpected-token",
                        "expected `,` or `)` in capability list",
                    );
                    return Err(());
                }
            }
        }

        Ok((ret_type, err_type, uses))
    }

    fn parse_fn(&mut self, pub_span: Option<Span>) -> Result<FnDecl, ()> {
        let kw_span = self.expect(TokenKind::Fn, "expected `fn`")?;
        let start = pub_span.unwrap_or(kw_span);
        let (name, _) = self.expect_ident("function name")?;
        let type_params = self.parse_optional_type_params()?;
        let params = self.parse_param_list()?;
        let (ret_type, err_type, uses) = self.parse_fn_sig_tail()?;

        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        loop {
            if self.peek_non_newline_is(TokenKind::Requires) {
                self.skip_newlines();
                self.advance();
                requires.push(self.parse_expr_no_struct_lit()?);
            } else if self.peek_non_newline_is(TokenKind::Ensures) {
                self.skip_newlines();
                self.advance();
                ensures.push(self.parse_expr_no_struct_lit()?);
            } else {
                break;
            }
        }

        self.skip_newlines();
        let body = self.parse_block()?;
        let end = body.span;

        Ok(FnDecl {
            is_pub: pub_span.is_some(),
            name,
            type_params,
            params,
            ret_type,
            err_type,
            uses,
            requires,
            ensures,
            body,
            span: start.merge(end),
        })
    }

    fn parse_extern_fn(&mut self, pub_span: Option<Span>) -> Result<ExternFnDecl, ()> {
        let kw_span = self.expect(TokenKind::Extern, "expected `extern`")?;
        let start = pub_span.unwrap_or(kw_span);
        let c_name = if let TokenKind::StrLit(s) = self.current_kind().clone() {
            self.advance();
            Some(s)
        } else {
            None
        };
        self.expect(TokenKind::Fn, "expected `fn` after `extern`")?;
        let (name, _) = self.expect_ident("extern function name")?;
        let params = self.parse_param_list()?;
        let mut end = self.prev_span();
        let ret_type = if self.peek_non_newline_is(TokenKind::Arrow) {
            self.skip_newlines();
            self.advance();
            let ty = self.parse_type()?;
            end = ty.span();
            Some(ty)
        } else {
            None
        };
        Ok(ExternFnDecl {
            is_pub: pub_span.is_some(),
            name,
            c_name,
            params,
            ret_type,
            span: start.merge(end),
        })
    }

    fn parse_test(&mut self) -> Result<TestDecl, ()> {
        let start = self.expect(TokenKind::Test, "expected `test`")?;
        let name = match self.current_kind().clone() {
            TokenKind::StrLit(s) => {
                self.advance();
                s
            }
            _ => {
                self.error_here("E0101", "expected-string", "expected test name string literal");
                return Err(());
            }
        };
        self.skip_newlines();
        let body = self.parse_block()?;
        let end = body.span;
        Ok(TestDecl {
            name,
            body,
            span: start.merge(end),
        })
    }

    fn parse_type(&mut self) -> Result<TypeExpr, ()> {
        if self.check(TokenKind::LParen) {
            let start = self.current_span();
            self.advance();
            self.skip_newlines();
            if self.check(TokenKind::RParen) {
                let end = self.current_span();
                self.advance();
                return Ok(TypeExpr::Unit(start.merge(end)));
            }
            let first = self.parse_type()?;
            self.skip_newlines();
            if self.check(TokenKind::RParen) {
                self.advance();
                return Ok(first);
            }
            if !self.check(TokenKind::Comma) {
                self.error_here(
                    "E0101",
                    "unexpected-token",
                    "expected `,` or `)` in tuple type",
                );
                return Err(());
            }
            self.advance(); // ','
            let mut elems = vec![first];
            loop {
                self.skip_newlines();
                if self.check(TokenKind::RParen) {
                    let end = self.current_span();
                    self.advance();
                    if elems.len() < 2 {
                        self.diags.push(Diagnostic::error(
                            "E0101",
                            "invalid-tuple-type",
                            start.merge(end),
                            "tuple type must have at least 2 elements",
                        ));
                        return Err(());
                    }
                    return Ok(TypeExpr::Tuple {
                        elems,
                        span: start.merge(end),
                    });
                }
                if self.is_eof() {
                    self.error_here("E0101", "unclosed-paren", "expected `)` in tuple type");
                    return Err(());
                }
                elems.push(self.parse_type()?);
                self.skip_newlines();
                if self.check(TokenKind::Comma) {
                    self.advance();
                } else if !self.check(TokenKind::RParen) {
                    self.error_here(
                        "E0101",
                        "unexpected-token",
                        "expected `,` or `)` in tuple type",
                    );
                    return Err(());
                }
            }
        }

        if self.check(TokenKind::Fn) {
            let start = self.current_span();
            self.advance();
            self.expect(TokenKind::LParen, "expected `(` after `fn` in function type")?;
            let mut params = Vec::new();
            let rparen_span = loop {
                self.skip_newlines();
                if self.check(TokenKind::RParen) {
                    let sp = self.current_span();
                    self.advance();
                    break sp;
                }
                if self.is_eof() {
                    self.error_here(
                        "E0101",
                        "unclosed-paren",
                        "expected `)` in function type parameter list",
                    );
                    return Err(());
                }
                params.push(self.parse_type()?);
                self.skip_newlines();
                if self.check(TokenKind::Comma) {
                    self.advance();
                } else if !self.check(TokenKind::RParen) {
                    self.error_here(
                        "E0101",
                        "unexpected-token",
                        "expected `,` or `)` in function type",
                    );
                    return Err(());
                }
            };
            let (ret, end) = if self.peek_non_newline_is(TokenKind::Arrow) {
                self.skip_newlines();
                self.advance();
                let ret_ty = self.parse_type()?;
                let end = ret_ty.span();
                (ret_ty, end)
            } else {
                (TypeExpr::Unit(rparen_span), rparen_span)
            };
            return Ok(TypeExpr::Fn {
                params,
                ret: Box::new(ret),
                span: start.merge(end),
            });
        }

        let (name, start) = self.expect_ident("type name")?;
        if self.check(TokenKind::LBracket) {
            let (args, end) = self.parse_type_arg_list()?;
            Ok(TypeExpr::Named {
                name,
                args,
                span: start.merge(end),
            })
        } else if name == "Unit" {
            Ok(TypeExpr::Unit(start))
        } else {
            Ok(TypeExpr::Named {
                name,
                args: Vec::new(),
                span: start,
            })
        }
    }

    fn parse_type_arg_list(&mut self) -> Result<(Vec<TypeExpr>, Span), ()> {
        self.expect(TokenKind::LBracket, "expected `[`")?;
        let mut args = Vec::new();
        loop {
            self.skip_newlines();
            if self.check(TokenKind::RBracket) {
                let end = self.current_span();
                self.advance();
                return Ok((args, end));
            }
            if self.is_eof() {
                self.error_here("E0101", "unclosed-bracket", "expected `]` in type arguments");
                return Err(());
            }
            args.push(self.parse_type()?);
            self.skip_newlines();
            if self.check(TokenKind::Comma) {
                self.advance();
            } else if !self.check(TokenKind::RBracket) {
                self.error_here(
                    "E0101",
                    "unexpected-token",
                    "expected `,` or `]` in type arguments",
                );
                return Err(());
            }
        }
    }

    fn peek_after_matching_bracket(&self) -> Option<&TokenKind> {
        if !self.check(TokenKind::LBracket) {
            return None;
        }
        let mut idx = self.pos + 1;
        let mut depth = 1usize;
        while let Some(tok) = self.tokens.get(idx) {
            match tok.kind {
                TokenKind::LBracket => depth += 1,
                TokenKind::RBracket => {
                    depth -= 1;
                    if depth == 0 {
                        return self.tokens.get(idx + 1).map(|t| &t.kind);
                    }
                }
                TokenKind::Eof => return None,
                _ => {}
            }
            idx += 1;
        }
        None
    }

    fn parse_block(&mut self) -> Result<Block, ()> {
        let start = self.expect(TokenKind::LBrace, "expected `{`")?;
        let mut stmts = Vec::new();

        loop {
            self.skip_newlines();
            if self.check(TokenKind::RBrace) {
                let end = self.current_span();
                self.advance();
                return Ok(Block {
                    stmts,
                    span: start.merge(end),
                });
            }
            if self.is_eof() {
                self.error_here("E0101", "unclosed-brace", "expected `}` to close block");
                return Err(());
            }

            match self.parse_stmt() {
                Ok(stmt) => {
                    stmts.push(stmt);
                    if self.check(TokenKind::Newline) {
                        self.skip_newlines();
                    } else if !self.check(TokenKind::RBrace) && !self.is_eof() {
                        self.error_here(
                            "E0102",
                            "expected-newline",
                            "expected newline or `}` after statement",
                        );
                        self.sync_stmt();
                    }
                }
                Err(()) => {
                    self.sync_stmt();
                }
            }
        }
    }

    fn parse_stmt(&mut self) -> Result<Stmt, ()> {
        match self.current_kind() {
            TokenKind::Let => self.parse_let_stmt(),
            TokenKind::Return => self.parse_return_stmt(),
            TokenKind::Fail => self.parse_fail_stmt(),
            TokenKind::Break => {
                let span = self.current_span();
                self.advance();
                Ok(Stmt::Break(span))
            }
            TokenKind::Continue => {
                let span = self.current_span();
                self.advance();
                Ok(Stmt::Continue(span))
            }
            TokenKind::While => self.parse_while_stmt(),
            TokenKind::Loop => self.parse_loop_stmt(),
            TokenKind::For => self.parse_for_stmt(),
            _ => {
                let expr = self.parse_expr()?;
                if self.check(TokenKind::Eq) {
                    self.advance();
                    self.skip_newlines();
                    let value = self.parse_expr()?;
                    let span = expr.span.merge(value.span);
                    Ok(Stmt::Assign {
                        target: expr,
                        value,
                        span,
                    })
                } else {
                    Ok(Stmt::Expr(expr))
                }
            }
        }
    }

    fn parse_let_stmt(&mut self) -> Result<Stmt, ()> {
        let start = self.expect(TokenKind::Let, "expected `let`")?;
        let mutable = if self.check(TokenKind::Mut) {
            self.advance();
            true
        } else {
            false
        };
        if self.check(TokenKind::LParen) {
            let pattern = self.parse_bind_pattern(true, mutable)?;
            let ty = if self.check(TokenKind::Colon) {
                self.advance();
                Some(self.parse_type()?)
            } else {
                None
            };
            self.expect(TokenKind::Eq, "expected `=` in `let` binding")?;
            self.skip_newlines();
            let value = self.parse_expr()?;
            let span = start.merge(value.span);
            return Ok(Stmt::LetPattern {
                pattern,
                ty,
                value,
                span,
            });
        }
        let (name, _) = self.expect_ident("variable name")?;
        let ty = if self.check(TokenKind::Colon) {
            self.advance();
            Some(self.parse_type()?)
        } else {
            None
        };
        self.expect(TokenKind::Eq, "expected `=` in `let` binding")?;
        self.skip_newlines();
        let value = self.parse_expr()?;
        let span = start.merge(value.span);
        Ok(Stmt::Let {
            name,
            mutable,
            ty,
            value,
            span,
        })
    }

    fn parse_bind_pattern(&mut self, allow_mut: bool, default_mut: bool) -> Result<BindPattern, ()> {
        if self.check(TokenKind::LParen) {
            let start = self.current_span();
            self.advance();
            let mut elems = Vec::new();
            loop {
                self.skip_newlines();
                if self.check(TokenKind::RParen) {
                    let end = self.current_span();
                    self.advance();
                    let span = start.merge(end);
                    if elems.len() < 2 {
                        self.diags.push(Diagnostic::error(
                            "E0101",
                            "invalid-tuple-pattern",
                            span,
                            "tuple destructuring pattern must have at least 2 elements",
                        ));
                        return Err(());
                    }
                    return Ok(BindPattern::Tuple { elems, span });
                }
                if self.is_eof() {
                    self.error_here(
                        "E0101",
                        "unclosed-paren",
                        "expected `)` in destructuring pattern",
                    );
                    return Err(());
                }
                elems.push(self.parse_bind_pattern(allow_mut, default_mut)?);
                self.skip_newlines();
                if self.check(TokenKind::Comma) {
                    self.advance();
                } else if !self.check(TokenKind::RParen) {
                    self.error_here(
                        "E0101",
                        "unexpected-token",
                        "expected `,` or `)` in destructuring pattern",
                    );
                    return Err(());
                }
            }
        }
        let mut is_mut = default_mut;
        if self.check(TokenKind::Mut) {
            let mspan = self.current_span();
            self.advance();
            if !allow_mut {
                self.diags.push(Diagnostic::error(
                    "E0101",
                    "invalid-pattern",
                    mspan,
                    "`mut` is not allowed in `for` loop bindings",
                ));
                return Err(());
            }
            is_mut = true;
        }
        let (name, span) = self.expect_ident("binding name")?;
        if name == "_" {
            if is_mut && !default_mut {
                self.diags.push(Diagnostic::error(
                    "E0101",
                    "invalid-pattern",
                    span,
                    "wildcard `_` cannot be `mut`",
                ));
                return Err(());
            }
            Ok(BindPattern::Wildcard(span))
        } else {
            Ok(BindPattern::Ident {
                name,
                mutable: is_mut,
                span,
            })
        }
    }

    fn parse_return_stmt(&mut self) -> Result<Stmt, ()> {
        let start = self.expect(TokenKind::Return, "expected `return`")?;
        if matches!(
            self.current_kind(),
            TokenKind::Newline | TokenKind::RBrace | TokenKind::Eof
        ) {
            Ok(Stmt::Return {
                value: None,
                span: start,
            })
        } else {
            let value = self.parse_expr()?;
            let span = start.merge(value.span);
            Ok(Stmt::Return {
                value: Some(value),
                span,
            })
        }
    }

    fn parse_fail_stmt(&mut self) -> Result<Stmt, ()> {
        let start = self.expect(TokenKind::Fail, "expected `fail`")?;
        let value = self.parse_expr()?;
        let span = start.merge(value.span);
        Ok(Stmt::Fail { value, span })
    }

    fn parse_while_stmt(&mut self) -> Result<Stmt, ()> {
        let start = self.expect(TokenKind::While, "expected `while`")?;
        let cond = self.parse_expr_no_struct_lit()?;
        let body = self.parse_block()?;
        let span = start.merge(body.span);
        Ok(Stmt::While { cond, body, span })
    }

    fn parse_loop_stmt(&mut self) -> Result<Stmt, ()> {
        let start = self.expect(TokenKind::Loop, "expected `loop`")?;
        let body = self.parse_block()?;
        let span = start.merge(body.span);
        Ok(Stmt::Loop { body, span })
    }

    fn parse_for_stmt(&mut self) -> Result<Stmt, ()> {
        let start = self.expect(TokenKind::For, "expected `for`")?;
        let pattern_opt = if self.check(TokenKind::LParen) {
            Some(self.parse_bind_pattern(false, false)?)
        } else {
            None
        };
        let var = if pattern_opt.is_none() {
            let (v, _) = self.expect_ident("loop variable name")?;
            v
        } else {
            String::new()
        };
        self.expect(TokenKind::In, "expected `in` after loop variable")?;
        let first = self.parse_expr_no_struct_lit()?;
        let iter = if self.check(TokenKind::DotDot) || self.check(TokenKind::DotDotEq) {
            let inclusive = self.check(TokenKind::DotDotEq);
            self.advance();
            let end = self.parse_expr_no_struct_lit()?;
            ForIter::Range {
                start: first,
                end,
                inclusive,
            }
        } else {
            ForIter::Expr(first)
        };
        let body = self.parse_block()?;
        let span = start.merge(body.span);
        if let Some(pattern) = pattern_opt {
            Ok(Stmt::ForPattern {
                pattern,
                iter,
                body,
                span,
            })
        } else {
            Ok(Stmt::For {
                var,
                iter,
                body,
                span,
            })
        }
    }

    fn parse_expr(&mut self) -> Result<Expr, ()> {
        self.parse_expr_with_struct_lit(!self.no_struct_lit)
    }

    fn parse_expr_no_struct_lit(&mut self) -> Result<Expr, ()> {
        self.parse_expr_with_struct_lit(false)
    }

    fn parse_expr_with_struct_lit(&mut self, allow_struct_lit: bool) -> Result<Expr, ()> {
        let prev = self.no_struct_lit;
        self.no_struct_lit = !allow_struct_lit;
        let res = self.parse_top_expr();
        self.no_struct_lit = prev;
        res
    }

    fn parse_top_expr(&mut self) -> Result<Expr, ()> {
        match self.current_kind() {
            TokenKind::With => self.parse_with_expr(),
            TokenKind::Scope => self.parse_scope_expr(),
            TokenKind::Spawn => self.parse_spawn_expr(),
            TokenKind::If => self.parse_if_expr(),
            TokenKind::Match => self.parse_match_expr(),
            _ => self.parse_catch(),
        }
    }

    fn parse_scope_expr(&mut self) -> Result<Expr, ()> {
        let start = self.expect(TokenKind::Scope, "expected `scope`")?;
        self.skip_newlines();
        let body = self.parse_block()?;
        let span = start.merge(body.span);
        Ok(Expr {
            kind: ExprKind::Scope { body },
            span,
        })
    }

    fn parse_spawn_expr(&mut self) -> Result<Expr, ()> {
        let start = self.expect(TokenKind::Spawn, "expected `spawn`")?;
        let expr = self.parse_expr()?;
        let span = start.merge(expr.span);
        Ok(Expr {
            kind: ExprKind::Spawn {
                expr: Box::new(expr),
            },
            span,
        })
    }

    fn parse_with_expr(&mut self) -> Result<Expr, ()> {
        let start = self.expect(TokenKind::With, "expected `with`")?;
        let mut overrides = Vec::new();
        loop {
            let (cap, cstart) = self.expect_ident("capability name")?;
            self.expect(TokenKind::Dot, "expected `.` after capability name")?;
            let (method, _) = self.expect_ident("capability method name")?;
            let args = self.parse_arg_list()?;
            let cspan = cstart.merge(self.prev_span());
            overrides.push(CapOverride {
                cap,
                method,
                args,
                span: cspan,
            });
            if self.check(TokenKind::Comma) {
                self.advance();
                self.skip_newlines();
            } else {
                break;
            }
        }
        let body = self.parse_block()?;
        let span = start.merge(body.span);
        Ok(Expr {
            kind: ExprKind::With { overrides, body },
            span,
        })
    }

    fn parse_if_expr(&mut self) -> Result<Expr, ()> {
        let start = self.expect(TokenKind::If, "expected `if`")?;
        let cond = self.parse_expr_no_struct_lit()?;
        let then_block = self.parse_block()?;
        let mut end = then_block.span;

        let else_block = if self.peek_non_newline_is(TokenKind::Else) {
            self.skip_newlines();
            self.advance(); // else
            self.skip_newlines();
            if self.check(TokenKind::If) {
                let else_if = self.parse_if_expr()?;
                let s = else_if.span;
                end = s;
                Some(Block {
                    stmts: vec![Stmt::Expr(else_if)],
                    span: s,
                })
            } else {
                let blk = self.parse_block()?;
                end = blk.span;
                Some(blk)
            }
        } else {
            None
        };

        Ok(Expr {
            kind: ExprKind::If {
                cond: Box::new(cond),
                then_block,
                else_block,
            },
            span: start.merge(end),
        })
    }

    fn parse_match_expr(&mut self) -> Result<Expr, ()> {
        let start = self.expect(TokenKind::Match, "expected `match`")?;
        let scrutinee = self.parse_expr_no_struct_lit()?;
        self.expect(TokenKind::LBrace, "expected `{` in `match`")?;

        let mut arms = Vec::new();
        loop {
            self.skip_newlines();
            if self.check(TokenKind::RBrace) {
                let end = self.current_span();
                self.advance();
                return Ok(Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(scrutinee),
                        arms,
                    },
                    span: start.merge(end),
                });
            }
            if self.is_eof() {
                self.error_here("E0101", "unclosed-brace", "expected `}` to close `match`");
                return Err(());
            }

            let pattern = self.parse_pattern()?;
            let pspan = pattern_span(&pattern);
            self.expect(TokenKind::FatArrow, "expected `=>` after match pattern")?;
            self.skip_newlines();

            let body = if self.check(TokenKind::LBrace) {
                let blk = self.parse_block()?;
                let bspan = blk.span;
                Expr {
                    kind: ExprKind::Block(blk),
                    span: bspan,
                }
            } else {
                self.parse_expr_with_struct_lit(true)?
            };
            let aspan = pspan.merge(body.span);
            arms.push(MatchArm {
                pattern,
                body,
                span: aspan,
            });

            self.consume_member_sep("match")?;
        }
    }

    fn parse_pattern(&mut self) -> Result<Pattern, ()> {
        match self.current_kind().clone() {
            TokenKind::True => {
                let span = self.current_span();
                self.advance();
                Ok(Pattern::Bool(true, span))
            }
            TokenKind::False => {
                let span = self.current_span();
                self.advance();
                Ok(Pattern::Bool(false, span))
            }
            TokenKind::StrLit(s) => {
                let span = self.current_span();
                self.advance();
                Ok(Pattern::Str(s, span))
            }
            TokenKind::IntLit(n) => {
                let span = self.current_span();
                self.advance();
                Ok(Pattern::Int(n, span))
            }
            TokenKind::Minus => {
                let mspan = self.current_span();
                self.advance();
                match self.current_kind().clone() {
                    TokenKind::IntLit(n) => {
                        let ispan = self.current_span();
                        self.advance();
                        Ok(Pattern::Int(
                            n.checked_neg().unwrap_or(i64::MIN),
                            mspan.merge(ispan),
                        ))
                    }
                    _ => {
                        self.error_here(
                            "E0101",
                            "invalid-pattern",
                            "expected integer literal after `-` in pattern",
                        );
                        Err(())
                    }
                }
            }
            TokenKind::Ident(name) => {
                let start = self.current_span();
                self.advance();
                if name == "_" && !self.check(TokenKind::Dot) && !self.check(TokenKind::LParen) {
                    return Ok(Pattern::Wildcard(start));
                }
                if self.check(TokenKind::Dot) {
                    self.advance();
                    let (vname, vspan) = self.expect_ident("variant name")?;
                    let mut end = vspan;
                    let bindings = if self.check(TokenKind::LParen) {
                        let (b, bend) = self.parse_pattern_args()?;
                        end = bend;
                        b
                    } else {
                        Vec::new()
                    };
                    Ok(Pattern::Variant {
                        enum_name: Some(name),
                        variant_name: vname,
                        bindings,
                        span: start.merge(end),
                    })
                } else if self.check(TokenKind::LParen) {
                    let (bindings, end) = self.parse_pattern_args()?;
                    Ok(Pattern::Variant {
                        enum_name: None,
                        variant_name: name,
                        bindings,
                        span: start.merge(end),
                    })
                } else {
                    Ok(Pattern::Ident(name, start))
                }
            }
            TokenKind::LParen => {
                let start = self.current_span();
                self.advance();
                self.skip_newlines();
                if self.check(TokenKind::RParen) {
                    self.error_here(
                        "E0101",
                        "invalid-pattern",
                        "empty tuple pattern `()` is not supported",
                    );
                    return Err(());
                }
                let first = self.parse_pattern()?;
                self.skip_newlines();
                if self.check(TokenKind::RParen) {
                    self.advance();
                    return Ok(first);
                }
                if !self.check(TokenKind::Comma) {
                    self.error_here("E0101", "unexpected-token", "expected `,` or `)` in pattern");
                    return Err(());
                }
                self.advance();
                let mut elems = vec![first];
                loop {
                    self.skip_newlines();
                    if self.check(TokenKind::RParen) {
                        let end = self.current_span();
                        self.advance();
                        if elems.len() < 2 {
                            self.diags.push(Diagnostic::error(
                                "E0101",
                                "invalid-tuple-pattern",
                                start.merge(end),
                                "tuple pattern must have at least 2 elements",
                            ));
                            return Err(());
                        }
                        return Ok(Pattern::Tuple(elems, start.merge(end)));
                    }
                    if self.is_eof() {
                        self.error_here("E0101", "unclosed-paren", "expected `)` in pattern");
                        return Err(());
                    }
                    elems.push(self.parse_pattern()?);
                    self.skip_newlines();
                    if self.check(TokenKind::Comma) {
                        self.advance();
                    } else if !self.check(TokenKind::RParen) {
                        self.error_here(
                            "E0101",
                            "unexpected-token",
                            "expected `,` or `)` in pattern",
                        );
                        return Err(());
                    }
                }
            }
            _ => {
                self.error_here("E0101", "invalid-pattern", "expected match pattern");
                Err(())
            }
        }
    }

    fn parse_pattern_args(&mut self) -> Result<(Vec<Pattern>, Span), ()> {
        self.expect(TokenKind::LParen, "expected `(`")?;
        let mut bindings = Vec::new();
        loop {
            self.skip_newlines();
            if self.check(TokenKind::RParen) {
                let end = self.current_span();
                self.advance();
                return Ok((bindings, end));
            }
            if self.is_eof() {
                self.error_here("E0101", "unclosed-paren", "expected `)` in pattern");
                return Err(());
            }
            bindings.push(self.parse_pattern()?);
            self.skip_newlines();
            if self.check(TokenKind::Comma) {
                self.advance();
            } else if !self.check(TokenKind::RParen) {
                self.error_here("E0101", "unexpected-token", "expected `,` or `)` in pattern");
                return Err(());
            }
        }
    }

    fn parse_catch(&mut self) -> Result<Expr, ()> {
        let mut expr = self.parse_coalesce()?;
        while self.check(TokenKind::Catch) {
            self.advance();
            let (err_var, _) = self.expect_ident("error binding name")?;
            let handler = self.parse_block()?;
            let span = expr.span.merge(handler.span);
            expr = Expr {
                kind: ExprKind::Catch {
                    expr: Box::new(expr),
                    err_var,
                    handler,
                },
                span,
            };
        }
        Ok(expr)
    }

    fn parse_coalesce(&mut self) -> Result<Expr, ()> {
        let left = self.parse_or()?;
        if self.check(TokenKind::QuestionQuestion) {
            self.advance();
            self.skip_newlines();
            let right = self.parse_coalesce()?;
            let span = left.span.merge(right.span);
            Ok(Expr {
                kind: ExprKind::NullCoalesce {
                    expr: Box::new(left),
                    fallback: Box::new(right),
                },
                span,
            })
        } else {
            Ok(left)
        }
    }

    fn parse_or(&mut self) -> Result<Expr, ()> {
        let mut left = self.parse_and()?;
        while self.check(TokenKind::Or) {
            self.advance();
            self.skip_newlines();
            let right = self.parse_and()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Or,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_and(&mut self) -> Result<Expr, ()> {
        let mut left = self.parse_cmp()?;
        while self.check(TokenKind::And) {
            self.advance();
            self.skip_newlines();
            let right = self.parse_cmp()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn peek_next_non_newline_is(&self, offset: usize, kind: TokenKind) -> bool {
        let mut idx = self.pos + offset;
        while let Some(tok) = self.tokens.get(idx) {
            if tok.kind != TokenKind::Newline {
                return tok.kind == kind;
            }
            idx += 1;
        }
        false
    }

    fn parse_cmp(&mut self) -> Result<Expr, ()> {
        let mut left = self.parse_bit_or()?;
        loop {
            let op = match self.current_kind() {
                TokenKind::EqEq => {
                    self.advance();
                    BinOp::Eq
                }
                TokenKind::BangEq => {
                    self.advance();
                    BinOp::Neq
                }
                TokenKind::Lt => {
                    self.advance();
                    BinOp::Lt
                }
                TokenKind::LtEq => {
                    self.advance();
                    BinOp::Lte
                }
                TokenKind::Gt => {
                    self.advance();
                    BinOp::Gt
                }
                TokenKind::GtEq => {
                    self.advance();
                    BinOp::Gte
                }
                TokenKind::In => {
                    self.advance();
                    BinOp::In
                }
                TokenKind::Not if self.peek_next_non_newline_is(1, TokenKind::In) => {
                    self.advance(); // 'not'
                    self.skip_newlines();
                    self.advance(); // 'in'
                    BinOp::NotIn
                }
                _ => break,
            };
            self.skip_newlines();
            let right = self.parse_bit_or()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_bit_or(&mut self) -> Result<Expr, ()> {
        let mut left = self.parse_bit_xor()?;
        while self.check(TokenKind::Pipe) {
            self.advance();
            self.skip_newlines();
            let right = self.parse_bit_xor()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::BitOr,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_bit_xor(&mut self) -> Result<Expr, ()> {
        let mut left = self.parse_bit_and()?;
        while self.check(TokenKind::Caret) {
            self.advance();
            self.skip_newlines();
            let right = self.parse_bit_and()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::BitXor,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_bit_and(&mut self) -> Result<Expr, ()> {
        let mut left = self.parse_shift()?;
        while self.check(TokenKind::Amp) {
            self.advance();
            self.skip_newlines();
            let right = self.parse_shift()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::BitAnd,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_shift(&mut self) -> Result<Expr, ()> {
        let mut left = self.parse_add()?;
        loop {
            let op = match self.current_kind() {
                TokenKind::Shl => BinOp::Shl,
                TokenKind::Shr => BinOp::Shr,
                _ => break,
            };
            self.advance();
            self.skip_newlines();
            let right = self.parse_add()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_add(&mut self) -> Result<Expr, ()> {
        let mut left = self.parse_mul()?;
        loop {
            let op = match self.current_kind() {
                TokenKind::Plus => BinOp::Add,
                TokenKind::Minus => BinOp::Sub,
                _ => break,
            };
            self.advance();
            self.skip_newlines();
            let right = self.parse_mul()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_mul(&mut self) -> Result<Expr, ()> {
        let mut left = self.parse_unary()?;
        loop {
            let op = match self.current_kind() {
                TokenKind::Star => BinOp::Mul,
                TokenKind::Slash => BinOp::Div,
                TokenKind::Percent => BinOp::Mod,
                _ => break,
            };
            self.advance();
            self.skip_newlines();
            let right = self.parse_unary()?;
            let span = left.span.merge(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_unary(&mut self) -> Result<Expr, ()> {
        match self.current_kind() {
            TokenKind::Minus => {
                let start = self.current_span();
                self.advance();
                let operand = self.parse_unary()?;
                let span = start.merge(operand.span);
                Ok(Expr {
                    kind: ExprKind::Unary {
                        op: UnaryOp::Neg,
                        expr: Box::new(operand),
                    },
                    span,
                })
            }
            TokenKind::Not => {
                let start = self.current_span();
                self.advance();
                let operand = self.parse_unary()?;
                let span = start.merge(operand.span);
                Ok(Expr {
                    kind: ExprKind::Unary {
                        op: UnaryOp::Not,
                        expr: Box::new(operand),
                    },
                    span,
                })
            }
            TokenKind::Tilde => {
                let start = self.current_span();
                self.advance();
                let operand = self.parse_unary()?;
                let span = start.merge(operand.span);
                Ok(Expr {
                    kind: ExprKind::Unary {
                        op: UnaryOp::BitNot,
                        expr: Box::new(operand),
                    },
                    span,
                })
            }
            _ => self.parse_postfix(),
        }
    }

    fn parse_postfix(&mut self) -> Result<Expr, ()> {
        let mut expr = self.parse_primary()?;
        loop {
            match self.current_kind() {
                TokenKind::Question => {
                    let qspan = self.current_span();
                    self.advance();
                    let span = expr.span.merge(qspan);
                    expr = Expr {
                        kind: ExprKind::Try(Box::new(expr)),
                        span,
                    };
                }
                TokenKind::Dot => {
                    self.advance();
                    if let TokenKind::IntLit(idx) = *self.current_kind() {
                        let fspan = self.current_span();
                        self.advance();
                        let span = expr.span.merge(fspan);
                        if idx < 0 {
                            self.diags.push(Diagnostic::error(
                                "E0101",
                                "invalid-tuple-index",
                                fspan,
                                "tuple index must be non-negative",
                            ));
                            return Err(());
                        }
                        expr = Expr {
                            kind: ExprKind::TupleIndex {
                                base: Box::new(expr),
                                index: idx as usize,
                            },
                            span,
                        };
                    } else {
                        let (name, fspan) = self.expect_ident("field or method name")?;
                        let span = expr.span.merge(fspan);
                        expr = Expr {
                            kind: ExprKind::Field {
                                base: Box::new(expr),
                                name,
                            },
                            span,
                        };
                    }
                }
                TokenKind::LBracket => {
                    if matches!(self.peek_after_matching_bracket(), Some(TokenKind::LParen)) {
                        let (type_args, _) = self.parse_type_arg_list()?;
                        let args = self.parse_arg_list()?;
                        let span = expr.span.merge(self.prev_span());
                        expr = Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(expr),
                                type_args,
                                args,
                            },
                            span,
                        };
                    } else {
                        self.advance();
                        self.skip_newlines();
                        if self.check(TokenKind::Colon) {
                            let (end, step) = self.parse_slice_tail()?;
                            let end_span =
                                self.expect(TokenKind::RBracket, "expected `]` after slice")?;
                            let span = expr.span.merge(end_span);
                            expr = Expr {
                                kind: ExprKind::Slice {
                                    base: Box::new(expr),
                                    start: None,
                                    end,
                                    step,
                                },
                                span,
                            };
                        } else {
                            let e0 = self.parse_expr_with_struct_lit(true)?;
                            self.skip_newlines();
                            if self.check(TokenKind::Colon) {
                                let (end, step) = self.parse_slice_tail()?;
                                let end_span =
                                    self.expect(TokenKind::RBracket, "expected `]` after slice")?;
                                let span = expr.span.merge(end_span);
                                expr = Expr {
                                    kind: ExprKind::Slice {
                                        base: Box::new(expr),
                                        start: Some(Box::new(e0)),
                                        end,
                                        step,
                                    },
                                    span,
                                };
                            } else if self.check(TokenKind::Comma) {
                                let mut indices = vec![e0];
                                while self.check(TokenKind::Comma) {
                                    self.advance();
                                    self.skip_newlines();
                                    indices.push(self.parse_expr_with_struct_lit(true)?);
                                    self.skip_newlines();
                                }
                                let end_span = self.expect(
                                    TokenKind::RBracket,
                                    "expected `]` after index list",
                                )?;
                                let span = expr.span.merge(end_span);
                                expr = Expr {
                                    kind: ExprKind::IndexMulti {
                                        base: Box::new(expr),
                                        indices,
                                    },
                                    span,
                                };
                            } else {
                                let end =
                                    self.expect(TokenKind::RBracket, "expected `]` after index")?;
                                let span = expr.span.merge(end);
                                expr = Expr {
                                    kind: ExprKind::Index {
                                        base: Box::new(expr),
                                        index: Box::new(e0),
                                    },
                                    span,
                                };
                            }
                        }
                    }
                }
                TokenKind::LParen => {
                    let args = self.parse_arg_list()?;
                    let span = expr.span.merge(self.prev_span());
                    expr = Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(expr),
                            type_args: Vec::new(),
                            args,
                        },
                        span,
                    };
                }
                _ => break,
            }
        }
        Ok(expr)
    }

    fn parse_slice_tail(&mut self) -> Result<(Option<Box<Expr>>, Option<Box<Expr>>), ()> {
        self.advance(); // ':'
        self.skip_newlines();
        let end = if self.check(TokenKind::RBracket) || self.check(TokenKind::Colon) {
            None
        } else {
            let e = self.parse_expr_with_struct_lit(true)?;
            self.skip_newlines();
            Some(Box::new(e))
        };
        let step = if self.check(TokenKind::Colon) {
            self.advance(); // second ':'
            self.skip_newlines();
            if self.check(TokenKind::RBracket) {
                None
            } else {
                let s = self.parse_expr_with_struct_lit(true)?;
                self.skip_newlines();
                Some(Box::new(s))
            }
        } else {
            None
        };
        Ok((end, step))
    }

    fn parse_fstr_lit(&mut self, raw: &str, span: Span) -> Result<Expr, ()> {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum Mode {
            ExprBrace,
            PlainStr,
            NestedFStr,
        }

        let bytes = raw.as_bytes();
        let mut parts = Vec::new();
        let mut lit_buf = String::new();
        let mut i = 0usize;

        while i < bytes.len() {
            if raw[i..].starts_with("{{") {
                lit_buf.push('{');
                i += 2;
            } else if raw[i..].starts_with("}}") {
                lit_buf.push('}');
                i += 2;
            } else if bytes[i] == b'}' {
                self.diags.push(Diagnostic::error(
                    "E0101",
                    "unmatched-brace",
                    span,
                    "unmatched `}` in f-string literal",
                ));
                return Err(());
            } else if bytes[i] == b'{' {
                if !lit_buf.is_empty() {
                    parts.push(FStrPart::Literal(std::mem::take(&mut lit_buf)));
                }
                i += 1;
                let expr_start = i;
                let mut modes: Vec<Mode> = Vec::new();
                let mut expr_end: Option<usize> = None;

                while i < bytes.len() {
                    match modes.last().copied() {
                        None | Some(Mode::ExprBrace) => {
                            if bytes[i] == b'}' {
                                if modes.is_empty() {
                                    expr_end = Some(i);
                                    i += 1;
                                    break;
                                } else {
                                    modes.pop();
                                    i += 1;
                                }
                            } else if bytes[i] == b'{' {
                                modes.push(Mode::ExprBrace);
                                i += 1;
                            } else if raw[i..].starts_with("f\"")
                                && (i == expr_start
                                    || (!bytes[i - 1].is_ascii_alphanumeric()
                                        && bytes[i - 1] != b'_'))
                            {
                                modes.push(Mode::NestedFStr);
                                i += 2;
                            } else if bytes[i] == b'"' {
                                modes.push(Mode::PlainStr);
                                i += 1;
                            } else {
                                let ch = raw[i..].chars().next().unwrap();
                                i += ch.len_utf8();
                            }
                        }
                        Some(Mode::PlainStr) => {
                            if bytes[i] == b'\\' {
                                i += 1;
                                if i < bytes.len() {
                                    let ch = raw[i..].chars().next().unwrap();
                                    i += ch.len_utf8();
                                }
                            } else if bytes[i] == b'"' {
                                modes.pop();
                                i += 1;
                            } else {
                                let ch = raw[i..].chars().next().unwrap();
                                i += ch.len_utf8();
                            }
                        }
                        Some(Mode::NestedFStr) => {
                            if bytes[i] == b'\\' {
                                i += 1;
                                if i < bytes.len() {
                                    let ch = raw[i..].chars().next().unwrap();
                                    i += ch.len_utf8();
                                }
                            } else if raw[i..].starts_with("{{") || raw[i..].starts_with("}}") {
                                i += 2;
                            } else if bytes[i] == b'{' {
                                modes.push(Mode::ExprBrace);
                                i += 1;
                            } else if bytes[i] == b'"' {
                                modes.pop();
                                i += 1;
                            } else {
                                let ch = raw[i..].chars().next().unwrap();
                                i += ch.len_utf8();
                            }
                        }
                    }
                }

                let Some(end) = expr_end else {
                    self.diags.push(Diagnostic::error(
                        "E0101",
                        "unclosed-brace",
                        span,
                        "unclosed `{` in f-string literal",
                    ));
                    return Err(());
                };

                let sub_src = &raw[expr_start..end];
                let (mut sub_toks, sub_lex_diags) =
                    crate::lexer::tokenize_in_file(sub_src, span.file_id);
                if sub_lex_diags.has_errors() {
                    for mut d in sub_lex_diags.items {
                        d.span = shift_fstr_span(d.span, span, expr_start);
                        self.diags.push(d);
                    }
                    return Err(());
                }
                for tok in &mut sub_toks {
                    tok.span = shift_fstr_span(tok.span, span, expr_start);
                }
                let mut sub_parser = Parser::new(&sub_toks);
                let sub_expr = match sub_parser.parse_expr() {
                    Ok(e) => e,
                    Err(()) => {
                        self.diags.extend(sub_parser.diags);
                        return Err(());
                    }
                };
                sub_parser.skip_newlines();
                if !sub_parser.is_eof() {
                    sub_parser.error_here(
                        "E0101",
                        "unexpected-token",
                        "unexpected trailing tokens in f-string expression",
                    );
                    self.diags.extend(sub_parser.diags);
                    return Err(());
                }
                self.diags.extend(sub_parser.diags);
                parts.push(FStrPart::Expr(Box::new(sub_expr)));
            } else {
                let ch = raw[i..].chars().next().unwrap();
                lit_buf.push(ch);
                i += ch.len_utf8();
            }
        }

        if !lit_buf.is_empty() {
            parts.push(FStrPart::Literal(lit_buf));
        }

        Ok(Expr {
            kind: ExprKind::FStr(parts),
            span,
        })
    }

    fn parse_arg_list(&mut self) -> Result<Vec<Expr>, ()> {
        self.expect(TokenKind::LParen, "expected `(`")?;
        let mut args = Vec::new();
        loop {
            self.skip_newlines();
            if self.check(TokenKind::RParen) {
                self.advance();
                return Ok(args);
            }
            if self.is_eof() {
                self.error_here("E0101", "unclosed-paren", "expected `)` in argument list");
                return Err(());
            }
            args.push(self.parse_expr_with_struct_lit(true)?);
            self.skip_newlines();
            if self.check(TokenKind::Comma) {
                self.advance();
            } else if !self.check(TokenKind::RParen) {
                self.error_here(
                    "E0101",
                    "unexpected-token",
                    "expected `,` or `)` in argument list",
                );
                return Err(());
            }
        }
    }

    fn parse_primary(&mut self) -> Result<Expr, ()> {
        match self.current_kind().clone() {
            TokenKind::IntLit(n) => {
                let span = self.current_span();
                self.advance();
                Ok(Expr {
                    kind: ExprKind::Int(n),
                    span,
                })
            }
            TokenKind::FloatLit(v) => {
                let span = self.current_span();
                self.advance();
                Ok(Expr {
                    kind: ExprKind::Float(v),
                    span,
                })
            }
            TokenKind::True => {
                let span = self.current_span();
                self.advance();
                Ok(Expr {
                    kind: ExprKind::Bool(true),
                    span,
                })
            }
            TokenKind::False => {
                let span = self.current_span();
                self.advance();
                Ok(Expr {
                    kind: ExprKind::Bool(false),
                    span,
                })
            }
            TokenKind::StrLit(s) => {
                let span = self.current_span();
                self.advance();
                Ok(Expr {
                    kind: ExprKind::Str(s),
                    span,
                })
            }
            TokenKind::FStrLit(raw) => {
                let span = self.current_span();
                self.advance();
                self.parse_fstr_lit(&raw, span)
            }
            TokenKind::Ident(name) => {
                let start = self.current_span();
                self.advance();
                if !self.no_struct_lit && self.check(TokenKind::LBrace) {
                    self.parse_struct_lit(name, Vec::new(), start)
                } else if !self.no_struct_lit
                    && matches!(self.peek_after_matching_bracket(), Some(TokenKind::LBrace))
                {
                    let (type_args, _) = self.parse_type_arg_list()?;
                    self.parse_struct_lit(name, type_args, start)
                } else {
                    Ok(Expr {
                        kind: ExprKind::Ident(name),
                        span: start,
                    })
                }
            }
            TokenKind::SelfKw => {
                let span = self.current_span();
                self.advance();
                Ok(Expr {
                    kind: ExprKind::Ident("self".to_string()),
                    span,
                })
            }
            TokenKind::LParen => {
                let start = self.current_span();
                self.advance();
                self.skip_newlines();
                if self.check(TokenKind::RParen) {
                    let end = self.current_span();
                    self.advance();
                    return Ok(Expr {
                        kind: ExprKind::Unit,
                        span: start.merge(end),
                    });
                }
                let mut first = self.parse_expr_with_struct_lit(true)?;
                self.skip_newlines();
                if self.check(TokenKind::Comma) {
                    self.advance();
                    let mut elems = vec![first];
                    loop {
                        self.skip_newlines();
                        if self.check(TokenKind::RParen) {
                            let end = self.current_span();
                            self.advance();
                            let span = start.merge(end);
                            if elems.len() < 2 {
                                self.diags.push(Diagnostic::error(
                                    "E0101",
                                    "invalid-tuple",
                                    span,
                                    "tuple literal must have at least 2 elements",
                                ));
                                return Err(());
                            }
                            return Ok(Expr {
                                kind: ExprKind::Tuple(elems),
                                span,
                            });
                        }
                        if self.is_eof() {
                            self.error_here(
                                "E0101",
                                "unclosed-paren",
                                "expected `)` in tuple literal",
                            );
                            return Err(());
                        }
                        elems.push(self.parse_expr_with_struct_lit(true)?);
                        self.skip_newlines();
                        if self.check(TokenKind::Comma) {
                            self.advance();
                        } else if !self.check(TokenKind::RParen) {
                            self.error_here(
                                "E0101",
                                "unexpected-token",
                                "expected `,` or `)` in tuple literal",
                            );
                            return Err(());
                        }
                    }
                }
                let end = self.expect(TokenKind::RParen, "expected `)`")?;
                first.span = start.merge(end);
                Ok(first)
            }
            TokenKind::LBracket => {
                let start = self.current_span();
                self.advance();
                let mut elems = Vec::new();
                loop {
                    self.skip_newlines();
                    if self.check(TokenKind::RBracket) {
                        let end = self.current_span();
                        self.advance();
                        return Ok(Expr {
                            kind: ExprKind::List(elems),
                            span: start.merge(end),
                        });
                    }
                    if self.is_eof() {
                        self.error_here("E0101", "unclosed-bracket", "expected `]` in list literal");
                        return Err(());
                    }
                    elems.push(self.parse_expr_with_struct_lit(true)?);
                    self.skip_newlines();
                    if self.check(TokenKind::Comma) {
                        self.advance();
                    } else if !self.check(TokenKind::RBracket) {
                        self.error_here(
                            "E0101",
                            "unexpected-token",
                            "expected `,` or `]` in list literal",
                        );
                        return Err(());
                    }
                }
            }
            TokenKind::HashLBrace => self.parse_set_lit(),
            TokenKind::LBrace if self.is_map_literal_ahead() => self.parse_map_lit(),
            TokenKind::LBrace if !self.no_struct_lit => {
                let blk = self.parse_block()?;
                let span = blk.span;
                Ok(Expr {
                    kind: ExprKind::Block(blk),
                    span,
                })
            }
            TokenKind::With => self.parse_with_expr(),
            TokenKind::Scope => self.parse_scope_expr(),
            TokenKind::Spawn => self.parse_spawn_expr(),
            TokenKind::If => self.parse_if_expr(),
            TokenKind::Match => self.parse_match_expr(),
            TokenKind::Pipe => self.parse_closure_expr(),
            _ => {
                self.error_here("E0101", "expected-expr", "expected expression");
                Err(())
            }
        }
    }

    fn parse_closure_expr(&mut self) -> Result<Expr, ()> {
        let start = self.expect(TokenKind::Pipe, "expected `|`")?;
        let mut params = Vec::new();

        if self.check(TokenKind::Pipe) {
            self.advance();
        } else {
            loop {
                self.skip_newlines();
                if self.check(TokenKind::Pipe) {
                    self.advance();
                    break;
                }
                if self.is_eof() {
                    self.error_here(
                        "E0101",
                        "unclosed-pipe",
                        "expected `|` in closure parameter list",
                    );
                    return Err(());
                }
                let (pname, pstart) = self.expect_ident("closure parameter name")?;
                let (ty, end) = if self.check(TokenKind::Colon) {
                    self.advance();
                    self.skip_newlines();
                    let t = self.parse_type()?;
                    let tspan = t.span();
                    (Some(t), tspan)
                } else {
                    (None, pstart)
                };
                params.push(ClosureParam {
                    name: pname,
                    ty,
                    span: pstart.merge(end),
                });

                self.skip_newlines();
                if self.check(TokenKind::Comma) {
                    self.advance();
                } else if !self.check(TokenKind::Pipe) {
                    self.error_here(
                        "E0101",
                        "unexpected-token",
                        "expected `,` or `|` in closure parameter list",
                    );
                    return Err(());
                }
            }
        }

        let ret_type = if self.check(TokenKind::Arrow) {
            self.advance();
            Some(self.parse_type()?)
        } else {
            None
        };

        self.skip_newlines();
        let body = if self.check(TokenKind::LBrace) {
            let blk = self.parse_block()?;
            let bspan = blk.span;
            Expr {
                kind: ExprKind::Block(blk),
                span: bspan,
            }
        } else {
            self.parse_expr()?
        };

        let span = start.merge(body.span);
        Ok(Expr {
            kind: ExprKind::Closure {
                params,
                ret_type,
                body: Box::new(body),
            },
            span,
        })
    }

    fn parse_struct_lit(
        &mut self,
        name: String,
        type_args: Vec<TypeExpr>,
        start: Span,
    ) -> Result<Expr, ()> {
        self.expect(TokenKind::LBrace, "expected `{`")?;
        let mut fields = Vec::new();
        loop {
            self.skip_newlines();
            if self.check(TokenKind::RBrace) {
                let end = self.current_span();
                self.advance();
                return Ok(Expr {
                    kind: ExprKind::StructLit {
                        name,
                        type_args,
                        fields,
                    },
                    span: start.merge(end),
                });
            }
            if self.is_eof() {
                self.error_here(
                    "E0101",
                    "unclosed-brace",
                    "expected `}` to close struct literal",
                );
                return Err(());
            }
            let (fname, _) = self.expect_ident("field name")?;
            self.expect(TokenKind::Colon, "expected `:` after field name")?;
            self.skip_newlines();
            let val = self.parse_expr_with_struct_lit(true)?;
            fields.push((fname, val));
            self.consume_member_sep("struct literal")?;
        }
    }

    fn is_map_literal_ahead(&mut self) -> bool {
        if !self.check(TokenKind::LBrace) {
            return false;
        }
        let saved_pos = self.pos;
        let saved_diags_len = self.diags.items.len();
        let saved_no_struct = self.no_struct_lit;

        self.advance(); // '{'
        self.skip_newlines();
        let is_map = if self.check(TokenKind::Colon) {
            true
        } else if matches!(
            self.current_kind(),
            TokenKind::RBrace
                | TokenKind::Let
                | TokenKind::Return
                | TokenKind::Fail
                | TokenKind::Break
                | TokenKind::Continue
                | TokenKind::While
                | TokenKind::Loop
                | TokenKind::For
                | TokenKind::Eof
        ) {
            false
        } else {
            let ok = self.parse_expr_with_struct_lit(true).is_ok();
            self.skip_newlines();
            ok && self.check(TokenKind::Colon)
        };

        self.pos = saved_pos;
        self.diags.items.truncate(saved_diags_len);
        self.no_struct_lit = saved_no_struct;
        is_map
    }

    fn parse_map_lit(&mut self) -> Result<Expr, ()> {
        let start = self.expect(TokenKind::LBrace, "expected `{`")?;
        self.skip_newlines();
        if self.check(TokenKind::Colon) {
            self.advance();
            self.skip_newlines();
            let end = self.expect(TokenKind::RBrace, "expected `}` after `{:`")?;
            return Ok(Expr {
                kind: ExprKind::Map(Vec::new()),
                span: start.merge(end),
            });
        }
        let mut entries = Vec::new();
        loop {
            self.skip_newlines();
            if self.check(TokenKind::RBrace) {
                let end = self.current_span();
                self.advance();
                return Ok(Expr {
                    kind: ExprKind::Map(entries),
                    span: start.merge(end),
                });
            }
            if self.is_eof() {
                self.error_here("E0101", "unclosed-brace", "expected `}` in map literal");
                return Err(());
            }
            let key = self.parse_expr_with_struct_lit(true)?;
            self.skip_newlines();
            self.expect(TokenKind::Colon, "expected `:` after map key")?;
            self.skip_newlines();
            let val = self.parse_expr_with_struct_lit(true)?;
            entries.push((key, val));
            self.skip_newlines();
            if self.check(TokenKind::Comma) {
                self.advance();
            } else if !self.check(TokenKind::RBrace) {
                self.error_here(
                    "E0101",
                    "unexpected-token",
                    "expected `,` or `}` in map literal",
                );
                return Err(());
            }
        }
    }

    fn parse_set_lit(&mut self) -> Result<Expr, ()> {
        let start = self.expect(TokenKind::HashLBrace, "expected `#{`")?;
        let mut elems = Vec::new();
        loop {
            self.skip_newlines();
            if self.check(TokenKind::RBrace) {
                let end = self.current_span();
                self.advance();
                return Ok(Expr {
                    kind: ExprKind::Set(elems),
                    span: start.merge(end),
                });
            }
            if self.is_eof() {
                self.error_here("E0101", "unclosed-brace", "expected `}` in set literal");
                return Err(());
            }
            elems.push(self.parse_expr_with_struct_lit(true)?);
            self.skip_newlines();
            if self.check(TokenKind::Comma) {
                self.advance();
            } else if !self.check(TokenKind::RBrace) {
                self.error_here(
                    "E0101",
                    "unexpected-token",
                    "expected `,` or `}` in set literal",
                );
                return Err(());
            }
        }
    }
}

fn refinement_span(r: &Refinement) -> Span {
    match r {
        Refinement::Range { span, .. } => *span,
        Refinement::Predicate { span, .. } => *span,
    }
}

fn pattern_span(p: &Pattern) -> Span {
    match p {
        Pattern::Wildcard(s)
        | Pattern::Ident(_, s)
        | Pattern::Int(_, s)
        | Pattern::Bool(_, s)
        | Pattern::Str(_, s)
        | Pattern::Variant { span: s, .. }
        | Pattern::Tuple(_, s) => *s,
    }
}

fn shift_fstr_span(s: Span, outer: Span, expr_start_in_raw: usize) -> Span {
    let base_off = outer.start + 2 + expr_start_in_raw;
    let base_col = outer.col + 2 + expr_start_in_raw;
    Span {
        file_id: outer.file_id,
        start: base_off + s.start,
        end: base_off + s.end,
        line: outer.line,
        col: base_col + s.col.saturating_sub(1),
        end_line: outer.line,
        end_col: base_col + s.end_col.saturating_sub(1),
    }
}

fn token_desc(kind: &TokenKind) -> &'static str {
    match kind {
        TokenKind::Ident(_) => "identifier",
        TokenKind::IntLit(_) => "integer literal",
        TokenKind::FloatLit(_) => "float literal",
        TokenKind::StrLit(_) => "string literal",
        TokenKind::FStrLit(_) => "f-string literal",
        TokenKind::Fn => "`fn`",
        TokenKind::Let => "`let`",
        TokenKind::Mut => "`mut`",
        TokenKind::Type => "`type`",
        TokenKind::Distinct => "`distinct`",
        TokenKind::Where => "`where`",
        TokenKind::Struct => "`struct`",
        TokenKind::Enum => "`enum`",
        TokenKind::Error => "`error`",
        TokenKind::If => "`if`",
        TokenKind::Else => "`else`",
        TokenKind::Match => "`match`",
        TokenKind::For => "`for`",
        TokenKind::In => "`in`",
        TokenKind::While => "`while`",
        TokenKind::Loop => "`loop`",
        TokenKind::Break => "`break`",
        TokenKind::Continue => "`continue`",
        TokenKind::Return => "`return`",
        TokenKind::Fail => "`fail`",
        TokenKind::Catch => "`catch`",
        TokenKind::Uses => "`uses`",
        TokenKind::With => "`with`",
        TokenKind::Test => "`test`",
        TokenKind::Requires => "`requires`",
        TokenKind::Ensures => "`ensures`",
        TokenKind::True => "`true`",
        TokenKind::False => "`false`",
        TokenKind::And => "`and`",
        TokenKind::Or => "`or`",
        TokenKind::Not => "`not`",
        TokenKind::As => "`as`",
        TokenKind::Import => "`import`",
        TokenKind::Pub => "`pub`",
        TokenKind::Impl => "`impl`",
        TokenKind::Trait => "`trait`",
        TokenKind::SelfKw => "`self`",
        TokenKind::Scope => "`scope`",
        TokenKind::Spawn => "`spawn`",
        TokenKind::Extern => "`extern`",
        TokenKind::LParen => "`(`",
        TokenKind::RParen => "`)`",
        TokenKind::LBrace => "`{`",
        TokenKind::RBrace => "`}`",
        TokenKind::HashLBrace => "`#{`",
        TokenKind::LBracket => "`[`",
        TokenKind::RBracket => "`]`",
        TokenKind::Comma => "`,`",
        TokenKind::Colon => "`:`",
        TokenKind::Dot => "`.`",
        TokenKind::DotDot => "`..`",
        TokenKind::DotDotEq => "`..=`",
        TokenKind::Arrow => "`->`",
        TokenKind::FatArrow => "`=>`",
        TokenKind::Bang => "`!`",
        TokenKind::Question => "`?`",
        TokenKind::QuestionQuestion => "`??`",
        TokenKind::Pipe => "`|`",
        TokenKind::Plus => "`+`",
        TokenKind::Minus => "`-`",
        TokenKind::Star => "`*`",
        TokenKind::Slash => "`/`",
        TokenKind::Percent => "`%`",
        TokenKind::Amp => "`&`",
        TokenKind::Caret => "`^`",
        TokenKind::Tilde => "`~`",
        TokenKind::Shl => "`<<`",
        TokenKind::Shr => "`>>`",
        TokenKind::Eq => "`=`",
        TokenKind::EqEq => "`==`",
        TokenKind::BangEq => "`!=`",
        TokenKind::Lt => "`<`",
        TokenKind::LtEq => "`<=`",
        TokenKind::Gt => "`>`",
        TokenKind::GtEq => "`>=`",
        TokenKind::Newline => "newline",
        TokenKind::Eof => "end of file",
    }
}

/// Parse a token slice into an AST `Program` and diagnostics.
pub fn parse(tokens: &[Token]) -> (Program, DiagnosticBag) {
    let mut parser = Parser::new(tokens);
    let program = parser.parse_program();
    (program, parser.diags)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::tokenize;

    fn parse_ok(src: &str) -> Program {
        let (tokens, lex_diags) = tokenize(src);
        assert!(!lex_diags.has_errors(), "lex errors: {:?}", lex_diags.items);
        let (prog, parse_diags) = parse(&tokens);
        assert!(
            !parse_diags.has_errors(),
            "parse errors: {:?}",
            parse_diags.items
        );
        prog
    }

    #[test]
    fn parse_type_aliases_and_refinements() {
        let prog = parse_ok(
            r#"
type UserId = distinct Str where len > 0
type Port = distinct Int where 1..65535
type Temp = distinct Int where -40..=125
type NonZero = distinct Int where it != 0
type AboveMin = Int where it >= -10
type Alias = List[Option[Int]]
"#,
        );
        assert_eq!(prog.items.len(), 6);
        match &prog.items[2] {
            Item::TypeAlias(t) => {
                assert!(t.distinct);
                assert_eq!(t.name, "Temp");
                assert!(matches!(
                    t.refinement,
                    Some(Refinement::Range {
                        min: -40,
                        max: 125,
                        inclusive: true,
                        ..
                    })
                ));
            }
            other => panic!("unexpected: {:?}", other),
        }
        match &prog.items[4] {
            Item::TypeAlias(t) => {
                assert!(!t.distinct);
                assert!(matches!(
                    t.refinement,
                    Some(Refinement::Predicate {
                        target: RefineTarget::It,
                        op: BinOp::Gte,
                        value: -10,
                        ..
                    })
                ));
            }
            other => panic!("unexpected: {:?}", other),
        }
    }

    #[test]
    fn parse_struct_enum_error() {
        let prog = parse_ok(
            r#"
struct User {
    id: UserId
    name: Str, age: Int
}

enum Status {
    Active
    Suspended(reason: Str)
    Pair(Int, Str)
}

error AppErr {
    NotFound(key: Str)
    DivisionByZero
}
"#,
        );
        assert_eq!(prog.items.len(), 3);
        match &prog.items[0] {
            Item::Struct(s) => {
                assert_eq!(s.name, "User");
                assert_eq!(s.fields.len(), 3);
            }
            other => panic!("unexpected: {:?}", other),
        }
        match &prog.items[1] {
            Item::Enum(e) => {
                assert_eq!(e.variants.len(), 3);
                assert_eq!(e.variants[1].fields[0].name, "reason");
                assert_eq!(e.variants[2].fields[0].name, "_0");
                assert_eq!(e.variants[2].fields[1].name, "_1");
            }
            other => panic!("unexpected: {:?}", other),
        }
        match &prog.items[2] {
            Item::ErrorDecl(err) => {
                assert_eq!(err.variants.len(), 2);
            }
            other => panic!("unexpected: {:?}", other),
        }
    }

    #[test]
    fn parse_fn_contracts_and_no_struct_lit() {
        let prog = parse_ok(
            r#"
fn divide(a: Int, b: Int) -> Int ! AppErr uses (Io, Clock)
    requires b != 0
    ensures result * b == a
{
    if b == 0 {
        fail AppErr.DivisionByZero
    }
    return a / b
}
"#,
        );
        match &prog.items[0] {
            Item::Fn(f) => {
                assert_eq!(f.name, "divide");
                assert_eq!(f.params.len(), 2);
                assert!(f.ret_type.is_some());
                assert!(f.err_type.is_some());
                assert_eq!(f.uses, vec!["Io", "Clock"]);
                assert_eq!(f.requires.len(), 1);
                assert_eq!(f.ensures.len(), 1);
                assert_eq!(f.body.stmts.len(), 2);
            }
            other => panic!("unexpected: {:?}", other),
        }
    }

    #[test]
    fn parse_statements_and_loops() {
        let prog = parse_ok(
            r#"
fn demo(items: List[Int]) {
    let mut sum = 0
    for x in items {
        sum = sum + x
    }
    for i in 0..10 {
        if i == 5 {
            continue
        }
        sum = sum + i
    }
    for j in 1..=3 {
        sum = sum + j
    }
    while sum > 0 {
        sum = sum - 1
    }
    loop {
        break
    }
    return
}
"#,
        );
        match &prog.items[0] {
            Item::Fn(f) => assert_eq!(f.body.stmts.len(), 7),
            other => panic!("unexpected: {:?}", other),
        }
    }

    #[test]
    fn parse_expressions_precedence_and_match() {
        let prog = parse_ok(
            r#"
fn exprs(opt: Option[Int], status: Status) -> Int {
    let a = 1 + 2 * 3 - 4 / 2 % 2
    let b = not false and 1 < 2 or 3 >= 4
    let c = opt ?? 10
    let d = risk()? catch e {
        0
    }
    let e = with Clock.fixed(100), Rand.seeded(1) {
        Clock.now_ms()
    }
    let f = if a > 0 {
        1
    } else if a == 0 {
        2
    } else {
        3
    }
    let u = User { id: 1, name: "hi" }
    let xs = [1, 2, 3]
    let g = xs[0]
    let h = ()
    match status {
        Status.Active => 1
        Status.Suspended(reason) => {
            Io.println(reason)
            0
        }
        -1 => 99
        _ => 42
    }
}
"#,
        );
        match &prog.items[0] {
            Item::Fn(f) => {
                assert_eq!(f.body.stmts.len(), 11);
                // Check 1 + 2 * 3 - ...
                if let Stmt::Let { value, .. } = &f.body.stmts[0] {
                    assert!(matches!(
                        value.kind,
                        ExprKind::Binary { op: BinOp::Sub, .. }
                    ));
                } else {
                    panic!("expected let");
                }
            }
            other => panic!("unexpected: {:?}", other),
        }
    }

    #[test]
    fn parse_newlines_inside_parens_brackets_and_after_ops() {
        let prog = parse_ok(
            r#"
fn multi(
    a: Int,
    b: Int,
) -> Int {
    let xs = [
        1,
        2,
        3,
    ]
    let sum = a +
        b
    let c = xs[
        0
    ] ??
        0
    return sum + c
}
"#,
        );
        match &prog.items[0] {
            Item::Fn(f) => assert_eq!(f.body.stmts.len(), 4),
            other => panic!("unexpected: {:?}", other),
        }
    }

    #[test]
    fn parse_test_decl() {
        let prog = parse_ok(
            r#"
test "port validation" {
    let ok_port = Port(8080)
    assert_eq(ok_port.value, 8080)
}
"#,
        );
        match &prog.items[0] {
            Item::Test(t) => {
                assert_eq!(t.name, "port validation");
                assert_eq!(t.body.stmts.len(), 2);
            }
            other => panic!("unexpected: {:?}", other),
        }
    }

    #[test]
    fn parse_error_recovery() {
        let (tokens, _) = tokenize("fn bad( { }\nfn good() -> Int { return 1 }");
        let (prog, diags) = parse(&tokens);
        assert!(diags.has_errors());
        assert!(prog
            .items
            .iter()
            .any(|i| matches!(i, Item::Fn(f) if f.name == "good")));
    }

    #[test]
    fn parse_v02_imports_and_pub_items() {
        let prog = parse_ok(
            r#"
import "utils/math.mon"
import "json.mon" as json
pub type UserId = distinct Str where len > 0
pub struct Box[T: Display] {
    value: T
}
pub enum Choice[A, B] {
    Left(A)
    Right(B)
}
pub error NetErr {
    Timeout
}
pub trait Printable {
    fn show(self) -> Str uses (Io)
    fn reset(mut self, mut n: Int) ! NetErr
}
pub fn identity[T](x: T) -> T {
    return x
}
"#,
        );
        assert_eq!(prog.items.len(), 8);
        match &prog.items[0] {
            Item::Import(imp) => {
                assert_eq!(imp.path, "utils/math.mon");
                assert_eq!(imp.alias, None);
            }
            other => panic!("unexpected: {:?}", other),
        }
        match &prog.items[1] {
            Item::Import(imp) => {
                assert_eq!(imp.path, "json.mon");
                assert_eq!(imp.alias.as_deref(), Some("json"));
            }
            other => panic!("unexpected: {:?}", other),
        }
        match &prog.items[2] {
            Item::TypeAlias(t) => assert!(t.is_pub),
            other => panic!("unexpected: {:?}", other),
        }
        match &prog.items[3] {
            Item::Struct(s) => {
                assert!(s.is_pub);
                assert_eq!(s.type_params.len(), 1);
                assert_eq!(s.type_params[0].name, "T");
                assert_eq!(s.type_params[0].bound.as_deref(), Some("Display"));
            }
            other => panic!("unexpected: {:?}", other),
        }
        match &prog.items[4] {
            Item::Enum(e) => {
                assert!(e.is_pub);
                assert_eq!(e.type_params.len(), 2);
            }
            other => panic!("unexpected: {:?}", other),
        }
        match &prog.items[5] {
            Item::ErrorDecl(err) => assert!(err.is_pub),
            other => panic!("unexpected: {:?}", other),
        }
        match &prog.items[6] {
            Item::Trait(tr) => {
                assert!(tr.is_pub);
                assert_eq!(tr.name, "Printable");
                assert_eq!(tr.methods.len(), 2);
                assert!(!tr.methods[0].params[0].is_mut);
                assert_eq!(tr.methods[0].params[0].name, "self");
                assert!(matches!(
                    &tr.methods[0].params[0].ty,
                    TypeExpr::Named { name, args, .. } if name == "Self" && args.is_empty()
                ));
                assert!(tr.methods[1].params[0].is_mut);
                assert!(tr.methods[1].params[1].is_mut);
                assert_eq!(tr.methods[1].params[1].name, "n");
            }
            other => panic!("unexpected: {:?}", other),
        }
        match &prog.items[7] {
            Item::Fn(f) => {
                assert!(f.is_pub);
                assert_eq!(f.type_params.len(), 1);
                assert_eq!(f.type_params[0].name, "T");
            }
            other => panic!("unexpected: {:?}", other),
        }
    }

    #[test]
    fn parse_v02_impl_trait_and_inherent() {
        let prog = parse_ok(
            r#"
impl Counter {
    fn inc(mut self, by: Int) -> Int {
        self.count = self.count + by
        return self.count
    }
}

impl[T: Printable] Printable for Box[T] {
    fn show(self) -> Str uses (Io) {
        return self.value.show()
    }
}
"#,
        );
        assert_eq!(prog.items.len(), 2);
        match &prog.items[0] {
            Item::Impl(imp) => {
                assert!(imp.type_params.is_empty());
                assert_eq!(imp.trait_name, None);
                assert!(matches!(
                    &imp.target,
                    TypeExpr::Named { name, args, .. } if name == "Counter" && args.is_empty()
                ));
                assert_eq!(imp.methods.len(), 1);
                assert!(imp.methods[0].params[0].is_mut);
            }
            other => panic!("unexpected: {:?}", other),
        }
        match &prog.items[1] {
            Item::Impl(imp) => {
                assert_eq!(imp.type_params.len(), 1);
                assert_eq!(imp.trait_name.as_deref(), Some("Printable"));
                assert!(matches!(
                    &imp.target,
                    TypeExpr::Named { name, args, .. } if name == "Box" && args.len() == 1
                ));
                assert_eq!(imp.methods.len(), 1);
                assert!(!imp.methods[0].params[0].is_mut);
            }
            other => panic!("unexpected: {:?}", other),
        }
    }

    #[test]
    fn parse_v02_type_args_index_and_concurrency() {
        let prog = parse_ok(
            r#"
fn run_all(items: List[Int], raw: Str, idx: Int) -> Int {
    let a = identity[Int](42)
    let b = Json.decode[User](raw)
    let c = Box[Int] { value: 1 }
    let d = items[idx]
    let e = items[0]
    if items[idx] {
        Io.println("ok")
    }
    let res = scope {
        let t = spawn identity[Int](items[0] ?? 0)
        t.join()
    }
    return res
}
"#,
        );
        match &prog.items[0] {
            Item::Fn(f) => {
                assert_eq!(f.body.stmts.len(), 8);
                // a = identity[Int](42)
                if let Stmt::Let { value, .. } = &f.body.stmts[0] {
                    assert!(matches!(
                        &value.kind,
                        ExprKind::Call { type_args, args, .. } if type_args.len() == 1 && args.len() == 1
                    ));
                } else {
                    panic!("expected let a");
                }
                // b = Json.decode[User](raw)
                if let Stmt::Let { value, .. } = &f.body.stmts[1] {
                    assert!(matches!(
                        &value.kind,
                        ExprKind::Call { type_args, args, .. } if type_args.len() == 1 && args.len() == 1
                    ));
                } else {
                    panic!("expected let b");
                }
                // c = Box[Int] { value: 1 }
                if let Stmt::Let { value, .. } = &f.body.stmts[2] {
                    assert!(matches!(
                        &value.kind,
                        ExprKind::StructLit { name, type_args, fields }
                            if name == "Box" && type_args.len() == 1 && fields.len() == 1
                    ));
                } else {
                    panic!("expected let c");
                }
                // d = items[idx]
                if let Stmt::Let { value, .. } = &f.body.stmts[3] {
                    assert!(matches!(&value.kind, ExprKind::Index { .. }));
                } else {
                    panic!("expected let d");
                }
                // if items[idx] { ... } -> no_struct_lit prevents struct lit on `{`
                if let Stmt::Expr(Expr {
                    kind: ExprKind::If { cond, .. },
                    ..
                }) = &f.body.stmts[5]
                {
                    assert!(matches!(&cond.kind, ExprKind::Index { .. }));
                } else {
                    panic!("expected if items[idx]");
                }
                // scope { let t = spawn ... }
                if let Stmt::Let { value, .. } = &f.body.stmts[6] {
                    if let ExprKind::Scope { body } = &value.kind {
                        assert_eq!(body.stmts.len(), 2);
                        if let Stmt::Let { value: sv, .. } = &body.stmts[0] {
                            assert!(matches!(&sv.kind, ExprKind::Spawn { .. }));
                        } else {
                            panic!("expected let t = spawn ...");
                        }
                    } else {
                        panic!("expected scope");
                    }
                } else {
                    panic!("expected let res");
                }
            }
            other => panic!("unexpected: {:?}", other),
        }
    }

    #[test]
    fn parse_v02_edge_cases() {
        let prog = parse_ok(
            r#"
trait Empty {}
impl Empty {}
impl[T] Box[T] {
    pub fn get(self) -> T {
        return self.value
    }
}
impl Printable for Foo {
    fn show(self) -> Str {
        return "foo"
    }
}
fn nested(raw: Str, items: List[Bool], idx: Int) {
    let m = Json.decode[Map[Str, List[Int]]](raw)
    let b = Box[Option[Int]] { value: Some(1) }
    if (Box[Int] { value: 1 }).value == 1 {
        while items[idx] {
            break
        }
    }
}
"#,
        );
        assert_eq!(prog.items.len(), 5);
        assert!(matches!(&prog.items[0], Item::Trait(t) if t.methods.is_empty()));
        assert!(matches!(&prog.items[1], Item::Impl(i) if i.methods.is_empty()));
        match &prog.items[2] {
            Item::Impl(i) => {
                assert_eq!(i.type_params.len(), 1);
                assert!(i.trait_name.is_none());
                assert!(i.methods[0].is_pub);
            }
            other => panic!("unexpected: {:?}", other),
        }
        match &prog.items[3] {
            Item::Impl(i) => {
                assert!(i.type_params.is_empty());
                assert_eq!(i.trait_name.as_deref(), Some("Printable"));
            }
            other => panic!("unexpected: {:?}", other),
        }

        // `pub` cannot precede `test`
        let (tokens, _) = tokenize("pub test \"bad\" { }\nfn ok() {}");
        let (rec, diags) = parse(&tokens);
        assert!(diags.has_errors());
        assert!(rec
            .items
            .iter()
            .any(|i| matches!(i, Item::Fn(f) if f.name == "ok")));
    }

    #[test]
    fn parse_v03_extern_fn_types_and_closures() {
        let prog = parse_ok(
            r#"
extern fn c_rand() -> Int32
pub extern "c_abs" fn abs_val(x: Int) -> Int
extern fn log_msg(s: Str)

fn apply(f: fn(Int, Int) -> Int, cb: fn(Str), a: Int, b: Int) -> fn() -> Int {
    let c0 = || 42
    let c1 = |x| x * 2
    let c2 = |x: Int, y: Int| -> Int {
        return f(x, y)
    }
    let c3 = |x| {
        let tmp = x + 1
        tmp
    }
    let xs = [1, 2, 3]
    let mapped = xs.map(|x| x + 1).filter(|x| x > 1)
    let called = (|x| x + 1)(5)
    let nested = |x| |y| x + y
    let zero_block = || -> Int { return 42 }
    let with_struct = |x| Point { x: x, y: 0 }
    let ho = |g: fn(Int) -> Int| -> fn(Int) -> Int { return g }
    if |x| x > 0 {
        cb("cond")
    }
    cb("hi")
    return c0
}
"#,
        );
        assert_eq!(prog.items.len(), 4);

        match &prog.items[0] {
            Item::ExternFn(ef) => {
                assert!(!ef.is_pub);
                assert_eq!(ef.c_name, None);
                assert_eq!(ef.name, "c_rand");
                assert!(ef.params.is_empty());
                assert!(matches!(
                    &ef.ret_type,
                    Some(TypeExpr::Named { name, .. }) if name == "Int32"
                ));
            }
            other => panic!("unexpected: {:?}", other),
        }

        match &prog.items[1] {
            Item::ExternFn(ef) => {
                assert!(ef.is_pub);
                assert_eq!(ef.c_name.as_deref(), Some("c_abs"));
                assert_eq!(ef.name, "abs_val");
                assert_eq!(ef.params.len(), 1);
                assert!(ef.ret_type.is_some());
            }
            other => panic!("unexpected: {:?}", other),
        }

        match &prog.items[2] {
            Item::ExternFn(ef) => {
                assert!(!ef.is_pub);
                assert_eq!(ef.c_name, None);
                assert_eq!(ef.name, "log_msg");
                assert_eq!(ef.params.len(), 1);
                assert!(ef.ret_type.is_none());
            }
            other => panic!("unexpected: {:?}", other),
        }

        match &prog.items[3] {
            Item::Fn(f) => {
                assert!(matches!(
                    &f.params[0].ty,
                    TypeExpr::Fn { params, ret, .. }
                        if params.len() == 2
                            && matches!(&**ret, TypeExpr::Named { name, .. } if name == "Int")
                ));
                assert!(matches!(
                    &f.params[1].ty,
                    TypeExpr::Fn { params, ret, .. }
                        if params.len() == 1 && matches!(&**ret, TypeExpr::Unit(_))
                ));
                assert!(matches!(
                    &f.ret_type,
                    Some(TypeExpr::Fn { params, ret, .. })
                        if params.is_empty()
                            && matches!(&**ret, TypeExpr::Named { name, .. } if name == "Int")
                ));

                // c0 = || 42
                if let Stmt::Let { value, .. } = &f.body.stmts[0] {
                    assert!(matches!(
                        &value.kind,
                        ExprKind::Closure { params, ret_type: None, body }
                            if params.is_empty() && matches!(body.kind, ExprKind::Int(42))
                    ));
                } else {
                    panic!("expected c0");
                }

                // c1 = |x| x * 2
                if let Stmt::Let { value, .. } = &f.body.stmts[1] {
                    assert!(matches!(
                        &value.kind,
                        ExprKind::Closure { params, ret_type: None, body }
                            if params.len() == 1
                                && params[0].name == "x"
                                && params[0].ty.is_none()
                                && matches!(body.kind, ExprKind::Binary { op: BinOp::Mul, .. })
                    ));
                } else {
                    panic!("expected c1");
                }

                // c2 = |x: Int, y: Int| -> Int { return f(x, y) }
                if let Stmt::Let { value, .. } = &f.body.stmts[2] {
                    assert!(matches!(
                        &value.kind,
                        ExprKind::Closure { params, ret_type: Some(_), body }
                            if params.len() == 2
                                && params[0].ty.is_some()
                                && params[1].ty.is_some()
                                && matches!(body.kind, ExprKind::Block(_))
                    ));
                } else {
                    panic!("expected c2");
                }

                // c3 = |x| { ... }
                if let Stmt::Let { value, .. } = &f.body.stmts[3] {
                    assert!(matches!(
                        &value.kind,
                        ExprKind::Closure { params, ret_type: None, body }
                            if params.len() == 1 && matches!(body.kind, ExprKind::Block(_))
                    ));
                } else {
                    panic!("expected c3");
                }

                // mapped = xs.map(...).filter(...)
                if let Stmt::Let { value, .. } = &f.body.stmts[5] {
                    assert!(matches!(&value.kind, ExprKind::Call { .. }));
                } else {
                    panic!("expected mapped");
                }

                // called = (|x| x + 1)(5)
                if let Stmt::Let { value, .. } = &f.body.stmts[6] {
                    assert!(matches!(
                        &value.kind,
                        ExprKind::Call { callee, args, .. }
                            if matches!(callee.kind, ExprKind::Closure { .. }) && args.len() == 1
                    ));
                } else {
                    panic!("expected called");
                }

                // nested = |x| |y| x + y
                if let Stmt::Let { value, .. } = &f.body.stmts[7] {
                    assert!(matches!(
                        &value.kind,
                        ExprKind::Closure { body, .. }
                            if matches!(body.kind, ExprKind::Closure { .. })
                    ));
                } else {
                    panic!("expected nested");
                }

                // zero_block = || -> Int { return 42 }
                if let Stmt::Let { value, .. } = &f.body.stmts[8] {
                    assert!(matches!(
                        &value.kind,
                        ExprKind::Closure { params, ret_type: Some(_), body }
                            if params.is_empty() && matches!(body.kind, ExprKind::Block(_))
                    ));
                } else {
                    panic!("expected zero_block");
                }

                // with_struct = |x| Point { x: x, y: 0 }
                if let Stmt::Let { value, .. } = &f.body.stmts[9] {
                    assert!(matches!(
                        &value.kind,
                        ExprKind::Closure { body, .. }
                            if matches!(body.kind, ExprKind::StructLit { .. })
                    ));
                } else {
                    panic!("expected with_struct");
                }

                // ho = |g: fn(Int) -> Int| -> fn(Int) -> Int { return g }
                if let Stmt::Let { value, .. } = &f.body.stmts[10] {
                    assert!(matches!(
                        &value.kind,
                        ExprKind::Closure {
                            params,
                            ret_type: Some(TypeExpr::Fn { .. }),
                            body
                        } if params.len() == 1
                            && matches!(&params[0].ty, Some(TypeExpr::Fn { .. }))
                            && matches!(body.kind, ExprKind::Block(_))
                    ));
                } else {
                    panic!("expected ho");
                }

                // if |x| x > 0 { ... }
                if let Stmt::Expr(Expr {
                    kind: ExprKind::If { cond, .. },
                    ..
                }) = &f.body.stmts[11]
                {
                    assert!(matches!(&cond.kind, ExprKind::Closure { .. }));
                } else {
                    panic!("expected if with closure");
                }
            }
            other => panic!("unexpected: {:?}", other),
        }

        // Error recovery for extern and closures
        let (tokens, _) =
            tokenize("extern 123\nextern fn ok() -> Int\nfn after() { let x = |a|\n }\nfn tail() {}");
        let (rec, diags) = parse(&tokens);
        assert!(diags.has_errors());
        assert!(rec
            .items
            .iter()
            .any(|i| matches!(i, Item::ExternFn(ef) if ef.name == "ok")));
        assert!(rec
            .items
            .iter()
            .any(|i| matches!(i, Item::Fn(f) if f.name == "tail")));
    }

    #[test]
    fn parse_fstr_index_multi_and_slice() {
        let src = r#"
fn main() {
    let s1 = f"hello {name}, {a + 1}!"
    let s2 = f"escaped {{braces}} and {m["k"]}"
    let m1 = a[i, j]
    let m2 = a[i, j, k + 1]
    let sl1 = a[1:3]
    let sl2 = a[:3]
    let sl3 = a[1:]
    let sl4 = a[:]
    a[i, j] = v
}
"#;
        let prog = parse_ok(src);
        let Item::Fn(f) = &prog.items[0] else {
            panic!("expected fn");
        };

        // s1: f"hello {name}, {a + 1}!"
        let Stmt::Let { value: s1, .. } = &f.body.stmts[0] else {
            panic!("expected s1");
        };
        let ExprKind::FStr(parts1) = &s1.kind else {
            panic!("expected FStr, got {:?}", s1.kind);
        };
        assert_eq!(parts1.len(), 5);
        assert!(matches!(&parts1[0], FStrPart::Literal(s) if s == "hello "));
        assert!(matches!(&parts1[1], FStrPart::Expr(e) if matches!(&e.kind, ExprKind::Ident(n) if n == "name")));
        assert!(matches!(&parts1[2], FStrPart::Literal(s) if s == ", "));
        assert!(matches!(&parts1[3], FStrPart::Expr(e) if matches!(&e.kind, ExprKind::Binary { op: BinOp::Add, .. })));
        assert!(matches!(&parts1[4], FStrPart::Literal(s) if s == "!"));

        // s2: f"escaped {{braces}} and {m["k"]}"
        let Stmt::Let { value: s2, .. } = &f.body.stmts[1] else {
            panic!("expected s2");
        };
        let ExprKind::FStr(parts2) = &s2.kind else {
            panic!("expected FStr, got {:?}", s2.kind);
        };
        assert_eq!(parts2.len(), 2);
        assert!(matches!(&parts2[0], FStrPart::Literal(s) if s == "escaped {braces} and "));
        assert!(matches!(&parts2[1], FStrPart::Expr(e) if matches!(&e.kind, ExprKind::Index { .. })));

        // m1: a[i, j]
        let Stmt::Let { value: m1, .. } = &f.body.stmts[2] else {
            panic!("expected m1");
        };
        assert!(matches!(
            &m1.kind,
            ExprKind::IndexMulti { indices, .. } if indices.len() == 2
        ));

        // m2: a[i, j, k + 1]
        let Stmt::Let { value: m2, .. } = &f.body.stmts[3] else {
            panic!("expected m2");
        };
        assert!(matches!(
            &m2.kind,
            ExprKind::IndexMulti { indices, .. } if indices.len() == 3
        ));

        // sl1: a[1:3]
        let Stmt::Let { value: sl1, .. } = &f.body.stmts[4] else {
            panic!("expected sl1");
        };
        assert!(matches!(
            &sl1.kind,
            ExprKind::Slice { start: Some(_), end: Some(_), .. }
        ));

        // sl2: a[:3]
        let Stmt::Let { value: sl2, .. } = &f.body.stmts[5] else {
            panic!("expected sl2");
        };
        assert!(matches!(
            &sl2.kind,
            ExprKind::Slice { start: None, end: Some(_), .. }
        ));

        // sl3: a[1:]
        let Stmt::Let { value: sl3, .. } = &f.body.stmts[6] else {
            panic!("expected sl3");
        };
        assert!(matches!(
            &sl3.kind,
            ExprKind::Slice { start: Some(_), end: None, .. }
        ));

        // sl4: a[:]
        let Stmt::Let { value: sl4, .. } = &f.body.stmts[7] else {
            panic!("expected sl4");
        };
        assert!(matches!(
            &sl4.kind,
            ExprKind::Slice { start: None, end: None, .. }
        ));

        // a[i, j] = v
        let Stmt::Assign { target, value, .. } = &f.body.stmts[8] else {
            panic!("expected Assign, got {:?}", f.body.stmts[8]);
        };
        assert!(matches!(
            &target.kind,
            ExprKind::IndexMulti { indices, .. } if indices.len() == 2
        ));
        assert!(matches!(&value.kind, ExprKind::Ident(n) if n == "v"));
    }
}
