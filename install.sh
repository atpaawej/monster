#!/bin/sh
set -eu

REPO_OWNER="atpaawej"
REPO_NAME="monster"
INSTALL_DIR="$HOME/.monster/bin"
BIN_PATH="$INSTALL_DIR/monster"
MODE="remote"

usage() {
    cat <<'EOF'
Monster Installer

USAGE:
  sh install.sh [--local | --from-source]

OPTIONS:
  --local, --from-source   Build from current Monster repository via `cargo build --release`
  -h, --help               Show this help message
EOF
}

while [ "$#" -gt 0 ]; do
    case "$1" in
        --local|--from-source)
            MODE="local"
            shift
            ;;
        -h|--help)
            usage
            exit 0
            ;;
        *)
            printf 'error: unknown option `%s`\n' "$1" >&2
            usage >&2
            exit 2
            ;;
    esac
done

in_monster_repo() {
    [ -f "Cargo.toml" ] && grep -q 'name = "monster"' Cargo.toml 2>/dev/null
}

install_from_source() {
    if ! in_monster_repo; then
        printf 'error: --local / --from-source must be run from the Monster repository root\n' >&2
        exit 1
    fi
    if ! command -v cargo >/dev/null 2>&1; then
        printf 'error: `cargo` is required to build Monster from source\n' >&2
        exit 1
    fi

    printf 'Building Monster from source (release)...\n'
    cargo build --release

    if [ ! -f "target/release/monster" ]; then
        printf 'error: expected binary `target/release/monster` was not produced\n' >&2
        exit 1
    fi

    mkdir -p "$INSTALL_DIR"
    cp "target/release/monster" "$BIN_PATH"
    chmod 755 "$BIN_PATH"
    printf 'Installed %s\n' "$BIN_PATH"
}

detect_platform() {
    RAW_OS=$(uname -s)
    case "$RAW_OS" in
        Linux) OS="linux" ;;
        Darwin) OS="darwin" ;;
        *)
            printf 'error: unsupported operating system `%s`\n' "$RAW_OS" >&2
            exit 1
            ;;
    esac

    RAW_ARCH=$(uname -m)
    case "$RAW_ARCH" in
        x86_64|amd64) ARCH="x86_64" ;;
        aarch64|arm64) ARCH="aarch64" ;;
        *)
            printf 'error: unsupported architecture `%s`\n' "$RAW_ARCH" >&2
            exit 1
            ;;
    esac
}

download_file() {
    URL="$1"
    OUT="$2"
    if command -v curl >/dev/null 2>&1; then
        curl -fsSL "$URL" -o "$OUT"
        return $?
    elif command -v wget >/dev/null 2>&1; then
        wget -qO "$OUT" "$URL"
        return $?
    else
        printf 'error: neither `curl` nor `wget` is installed\n' >&2
        return 1
    fi
}

sha256_file() {
    FILE="$1"
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$FILE" | awk '{print $1}'
    elif command -v shasum >/dev/null 2>&1; then
        shasum -a 256 "$FILE" | awk '{print $1}'
    else
        printf 'error: neither `sha256sum` nor `shasum` found for checksum verification\n' >&2
        exit 1
    fi
}

install_from_release() {
    detect_platform
    ARCHIVE="monster-${OS}-${ARCH}.tar.gz"
    BASE_URL="https://github.com/${REPO_OWNER}/${REPO_NAME}/releases/latest/download"
    ARCHIVE_URL="${BASE_URL}/${ARCHIVE}"
    SUMS_URL="${BASE_URL}/SHA256SUMS"

    TMP_DIR=$(mktemp -d 2>/dev/null || mktemp -d -t monster_install)
    trap 'rm -rf "$TMP_DIR"' EXIT HUP INT TERM

    printf 'Downloading %s...\n' "$ARCHIVE_URL"
    if ! download_file "$ARCHIVE_URL" "$TMP_DIR/$ARCHIVE" || ! download_file "$SUMS_URL" "$TMP_DIR/SHA256SUMS"; then
        printf '\nCould not download Monster release `%s`.\n' "$ARCHIVE" >&2
        printf 'The GitHub repository may be private, offline, or have no release for %s-%s yet.\n' "$OS" "$ARCH" >&2
        if in_monster_repo; then
            printf '\nInside Monster repository: build and install locally with:\n' >&2
            printf '  sh install.sh --from-source\n' >&2
        fi
        exit 1
    fi

    EXPECTED_SUM=$(grep "[ *]${ARCHIVE}\$" "$TMP_DIR/SHA256SUMS" | awk '{print $1}' | head -n 1 || true)
    if [ -z "$EXPECTED_SUM" ]; then
        printf 'error: checksum for `%s` not found in SHA256SUMS\n' "$ARCHIVE" >&2
        exit 1
    fi
    ACTUAL_SUM=$(sha256_file "$TMP_DIR/$ARCHIVE")
    if [ "$ACTUAL_SUM" != "$EXPECTED_SUM" ]; then
        printf 'error: SHA256 checksum mismatch for `%s`\n' "$ARCHIVE" >&2
        printf '  expected: %s\n  actual:   %s\n' "$EXPECTED_SUM" "$ACTUAL_SUM" >&2
        exit 1
    fi
    printf 'Verified SHA256 checksum (%s).\n' "$ARCHIVE"

    mkdir -p "$TMP_DIR/extract"
    tar -xzf "$TMP_DIR/$ARCHIVE" -C "$TMP_DIR/extract"
    if [ ! -f "$TMP_DIR/extract/monster" ]; then
        printf 'error: archive `%s` did not contain `monster` binary\n' "$ARCHIVE" >&2
        exit 1
    fi

    mkdir -p "$INSTALL_DIR"
    cp "$TMP_DIR/extract/monster" "$BIN_PATH"
    chmod 755 "$BIN_PATH"
    printf 'Installed %s\n' "$BIN_PATH"
}

if [ "$MODE" = "local" ]; then
    install_from_source
else
    install_from_release
fi

LINKED_LOCAL=0
if [ -d "$HOME/.local/bin" ]; then
    ln -sf "$BIN_PATH" "$HOME/.local/bin/monster"
    printf 'Symlinked %s/.local/bin/monster -> %s\n' "$HOME" "$BIN_PATH"
    LINKED_LOCAL=1
fi

ON_PATH=0
case ":${PATH:-}:" in
    *":$INSTALL_DIR:"*) ON_PATH=1 ;;
esac
if [ "$LINKED_LOCAL" -eq 1 ]; then
    case ":${PATH:-}:" in
        *":$HOME/.local/bin:"*) ON_PATH=1 ;;
    esac
fi

if [ "$ON_PATH" -eq 0 ]; then
    printf '\nAdd Monster to your PATH by adding this line to ~/.bashrc or ~/.zshrc:\n'
    printf '  export PATH="$HOME/.monster/bin:$PATH"\n\n'
fi

printf 'Running toolchain check (`monster doctor`)...\n'
"$BIN_PATH" doctor
