#!/usr/bin/env python3
"""Verify Palomar Lean source requirements before running Lake builds."""

from __future__ import annotations

import os
import re
from pathlib import Path

COMMENT_MARKER = re.compile(r"/-|-/")
ID_LETTER_LIKE = (
    r"\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1-\u03a2\u03a4-\u03a9"
    r"\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f"
    r"\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f"
)
ID_FIRST = rf"A-Za-z_{ID_LETTER_LIKE}"
ID_REST = rf"{ID_FIRST}0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
ID_CONT = re.compile(rf"[{ID_REST}]|\.[{ID_FIRST}«]")


def has_module_header(text: str) -> bool:
    idx = 0
    while idx < len(text):
        if text[idx] in " \r\n":
            idx += 1
        elif text.startswith("--", idx):
            end = text.find("\n", idx + 2)
            idx = len(text) if end < 0 else end + 1
        elif text.startswith("/-", idx) and not text.startswith(("/--", "/-!"), idx):
            idx += 3
            depth = 1
            while depth:
                marker = COMMENT_MARKER.search(text, idx)
                if marker is None:
                    break
                depth += 1 if marker.group() == "/-" else -1
                idx = marker.end()
            if depth:
                return False
        else:
            return text.startswith("module", idx) and (ID_CONT.match(text, idx + 6) is None)
    return False


def physical_lines(text: str) -> int:
    return text.count("\n") + int(bool(text) and not text.endswith("\n"))


def main() -> int:
    root = Path(__file__).resolve().parents[1]
    failed = False
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        dirnames[:] = sorted(
            d for d in dirnames
            if d not in {".git", ".lake"} and not (Path(dirpath) / d).is_symlink()
        )
        for name in sorted(filenames):
            if not name.endswith(".lean"):
                continue
            path = Path(dirpath) / name
            rel = path.relative_to(root)
            if path.is_symlink():
                print(f"{rel}: symlinks are not allowed")
                failed = True
                continue
            raw = path.read_bytes()
            if raw.startswith(b"\xef\xbb\xbf"):
                print(f"{rel}: UTF-8 BOM is not allowed before module header")
                failed = True
                continue
            text = raw.decode("utf-8")
            if name != "lakefile.lean" and not has_module_header(text):
                print(f"{rel}: missing `module` header keyword")
                failed = True
            lines = physical_lines(text)
            if lines > 10_000:
                print(f"{rel}: {lines} lines exceeds 10,000-line limit")
                failed = True
            if rel.as_posix() == "Challenge.lean":
                if lines > 1_000 or len(raw) > 100 * 1024:
                    print(f"{rel}: exceeds Challenge limits (1,000 lines / 100 KiB)")
                    failed = True
    if not failed:
        print("Lean source checks passed.")
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
