#!/usr/bin/env python3
"""Fingerprint the versioned Lean sources and build inputs, independent of line endings."""
import hashlib
import os
from pathlib import Path

root = Path(__file__).resolve().parents[1]
configuration = [
    "lean-toolchain", "lakefile.toml", "lake-manifest.json", "formalization.yaml",
    "comparator.json", "comparisons/all.json", "comparisons/krylov.json",
]
paths = []
for current, directories, names in os.walk(root):
    directories[:] = [name for name in directories if name not in {".git", ".lake"}]
    paths.extend(Path(current, name) for name in names if name.endswith(".lean"))
print(f"Lean source modules: {len(paths)}")
paths.extend(root / name for name in configuration)
digest = hashlib.sha256()
for path in sorted(paths, key=lambda item: item.relative_to(root).as_posix()):
    relative = path.relative_to(root).as_posix()
    contents = path.read_bytes().replace(b"\r\n", b"\n")
    file_hash = hashlib.sha256(contents).digest()
    digest.update(relative.encode("utf-8") + b"\0" + file_hash)
print(f"SHA-256 of source paths and file hashes: {digest.hexdigest()}")
