#!/usr/bin/env python3
"""Fetch public, locked inputs only. For an offline run set U265_INPUTS to a
directory with the 12 archives at its root and the .ltar objects under cache/."""
import csv
import hashlib
import json
import os
import platform
import subprocess
import tarfile
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parent
os.chdir(root)
if platform.system() != "Linux" or platform.machine() != "x86_64":
    raise SystemExit("The bundled bootstrap is for Linux x86_64.")
if (root / ".lake").exists():
    raise SystemExit("Use a clean directory without .lake.")
local = os.environ.get("U265_INPUTS")
assets = Path(local).resolve() if local else root / ".inputs"
packages = root / ".lake/packages"
cache = assets / "cache"
lock = json.loads((here / "sources.lock.json").read_text())
with (here / "mathlib-cache.lock.tsv").open() as f:
    modules = list(csv.DictReader(f, delimiter="\t"))
if len({x["file"] for x in modules}) != len(modules):
    raise SystemExit("Duplicate cache key")

def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

def checked_batch(folder, items):
    # Each item is (local name, SHA-256, public upstream URL).
    if not local:
        folder.mkdir(parents=True, exist_ok=True)
    for attempt in range(4):
        missing = [(n, h, url) for n, h, url in items
                   if not (folder/n).is_file() or sha(folder/n) != h]
        if not missing:
            print(f"SHA-256 verified for {len(items)} immutable inputs", flush=True)
            return
        if local or attempt == 3:
            raise SystemExit(f"Missing or incorrect input, first failure: {missing[0][0]}")
        print(f"Download attempt {attempt+1}, {len(missing)} objects", flush=True)
        cfg = "".join(f'url = "{url}"\noutput = "{n}"\n' for n, _, url in missing)
        subprocess.run(["curl", "-q", "--silent", "--show-error", "--fail", "--location",
                        "--proto", "=https", "--proto-redir", "=https", "--retry", "2",
                        "--max-time", "300", "--parallel", "--parallel-max", "36",
                        "--config", "-"], cwd=folder, input=cfg, text=True, check=False)

def untar(archive, target, strip=0, only=None):
    target.mkdir(parents=True, exist_ok=True)
    cmd = ["tar", "--no-same-owner", "-xf", str(archive), "-C", str(target)]
    if strip:
        cmd += ["--strip-components", str(strip)]
    if only:
        cmd.append(only)
    subprocess.run(cmd, check=True)

print("Mode:", "offline archives" if local else "fresh public downloads", flush=True)
checked_batch(assets, [(s["filename"], s["sha256"], s["url"]) for s in lock])
for s in lock:
    n = s["name"]
    src = assets / s["filename"]
    if n == "Lean":
        untar(src, root / ".toolchain", 1)
    elif n == "leantar":
        untar(src, root / ".leantar", 1)
    elif n == "ProofWidgetsJS":
        untar(src, packages / "proofwidgets/.lake/build", only="./js")
    else:
        with tarfile.open(src) as ar:
            ar.next()
            if ar.pax_headers.get("comment") != s["commit"]:
                raise SystemExit(f"Wrong git archive revision for {n}")
        untar(src, packages / n, 1)
    print("OK", n, s.get("commit", ""), s["sha256"], flush=True)
subprocess.run([str(root/".toolchain/bin/lean"), "--version"], check=True)
subprocess.run([str(root/".leantar/leantar"), "--version"], check=True)
if os.environ.get("U265_FROM_SOURCE") == "1":
    found = list(packages.rglob("*.olean"))
    if found:
        raise SystemExit(f"Unexpected compiled dependency: {found[0]}")
    print("Source build selected. No external package oleans or project oleans present.", flush=True)
    raise SystemExit(0)
checked_batch(cache, [(s["file"], s["sha256"],
                       "https://lakecache.blob.core.windows.net/mathlib4/f/" + s["file"])
                      for s in modules])
# The official leantar extraction convention distinguishes mathlib from
# its transitive packages. No U265 build products are in the input set.
paths = [({"file": str(cache/s["file"]), "base": ".lake/packages/mathlib"}
          if s["module"].startswith("Mathlib.") else str(cache/s["file"])) for s in modules]
subprocess.run([str(root/".leantar/leantar"), "-x", "-j", "-"],
               input=json.dumps(paths), text=True, check=True)
if (root/".lake/build").exists():
    raise SystemExit("Unexpected local build folder before compiling the project")
print("Verified external dependencies unpacked. No project build products present.", flush=True)
