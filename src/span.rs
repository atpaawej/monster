#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Span {
    pub file_id: u32,
    pub start: usize,
    pub end: usize,
    pub line: usize,
    pub col: usize,
    pub end_line: usize,
    pub end_col: usize,
}

impl Span {
    pub fn new(
        start: usize,
        end: usize,
        line: usize,
        col: usize,
        end_line: usize,
        end_col: usize,
    ) -> Self {
        Self {
            file_id: 0,
            start,
            end,
            line,
            col,
            end_line,
            end_col,
        }
    }

    pub fn new_in_file(
        file_id: u32,
        start: usize,
        end: usize,
        line: usize,
        col: usize,
        end_line: usize,
        end_col: usize,
    ) -> Self {
        Self {
            file_id,
            start,
            end,
            line,
            col,
            end_line,
            end_col,
        }
    }

    pub fn merge(self, other: Span) -> Span {
        if self.start == 0 && self.end == 0 {
            return other;
        }
        if other.start == 0 && other.end == 0 {
            return self;
        }
        let (start, line, col) = if self.start <= other.start {
            (self.start, self.line, self.col)
        } else {
            (other.start, other.line, other.col)
        };
        let (end, end_line, end_col) = if self.end >= other.end {
            (self.end, self.end_line, self.end_col)
        } else {
            (other.end, other.end_line, other.end_col)
        };
        Span {
            file_id: self.file_id,
            start,
            end,
            line,
            col,
            end_line,
            end_col,
        }
    }
}
