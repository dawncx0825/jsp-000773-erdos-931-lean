#!/usr/bin/env python3
"""Fetch the OpenAI Lean library (github.com/openai/math, directory `lean/`) into `oai_lean/`.

Only the modules listed in `scripts/openai_modules.txt` are copied: the transitive closure of
what `JSP773` imports, 747 files.  The commit is pinned; nothing here follows a branch.

Usage, from the project root:   python3 scripts/fetch_openai.py [--work DIR]
"""
from __future__ import annotations
import argparse, pathlib, shutil, subprocess, sys, tempfile

REPO = "https://github.com/openai/math"
# Pinned commit of openai/math.  Do not move without rebuilding: OAI module paths and statements
# have changed between revisions.
REV = "0a7d702ba75db81ba09de7600adeefcd637588c1"
SUBDIR = "lean"

def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default=None, help="clone into this directory instead of a temp one")
    args = ap.parse_args()

    root = pathlib.Path(__file__).resolve().parent.parent
    modules = [m.strip() for m in (root / "scripts" / "openai_modules.txt").read_text().split() if m.strip()]
    dest = root / "oai_lean"

    work = pathlib.Path(args.work) if args.work else pathlib.Path(tempfile.mkdtemp(prefix="oai-math-"))
    work.mkdir(parents=True, exist_ok=True)
    clone = work / "math"
    if not (clone / ".git").is_dir():
        subprocess.run(["git", "init", "-q", str(clone)], check=True)
        subprocess.run(["git", "-C", str(clone), "remote", "add", "origin", REPO], check=True)
    subprocess.run(["git", "-C", str(clone), "fetch", "-q", "--depth", "1", "--filter=blob:none",
                    "origin", REV], check=True)
    subprocess.run(["git", "-C", str(clone), "checkout", "-q", REV], check=True)

    src_root = clone / SUBDIR
    missing = []
    for mod in modules:
        rel = pathlib.Path(*mod.split(".")).with_suffix(".lean")
        src = src_root / rel
        if not src.is_file():
            missing.append(mod)
            continue
        out = dest / rel
        out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, out)
    if missing:
        print(f"missing {len(missing)} module(s) at {REV}:", file=sys.stderr)
        for m in missing[:20]:
            print("  " + m, file=sys.stderr)
        return 1
    print(f"copied {len(modules)} modules from {REPO}@{REV[:7]} into {dest}")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
