#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$repo_root"

for cmd in bwrap lake lean python3; do
  if ! command -v "$cmd" >/dev/null 2>&1; then
    echo "error: required command '$cmd' not found" >&2
    exit 1
  fi
done

prefix="$(lean --print-prefix)"
toolchain="$(tr -d '[:space:]' < lean-toolchain)"
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
  if [ ! -x "$prefix/bin/$tool" ]; then
    echo "error: toolchain $toolchain does not provide $tool at $prefix/bin/$tool" >&2
    exit 1
  fi
done

config="$(mktemp "${TMPDIR:-/tmp}/palomar-comparator.XXXXXX")"
trap 'rm -f "$config"' EXIT

python3 - comparator.json "$config" "$prefix" <<'PY'
import json
import pathlib
import sys

src, dst, prefix = sys.argv[1:]
cfg = json.loads(pathlib.Path(src).read_text(encoding="utf-8"))
if not isinstance(cfg, dict):
    raise SystemExit(f"error: {src} must be a JSON object")
if "external_kernels" in cfg:
    raise SystemExit(f"error: {src} must not specify external_kernels")
cfg.pop("enable_nanoda", None)
cfg["external_kernels"] = {
    "nanoda": [f"{prefix}/bin/nanoda_bin"],
    "con-ron": [f"{prefix}/bin/con-ron"],
}
pathlib.Path(dst).write_text(json.dumps(cfg, indent=2) + "\n", encoding="utf-8")
PY

lake exe cache get
lake comparator --config "$config"
