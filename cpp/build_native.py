"""Reproducible build script for the optional C++20 native extension ``sage_compendium.core._native``.

Usage:
    python cpp/build_native.py
"""

from __future__ import annotations

import importlib
import subprocess
import sys
import sysconfig
import time
from pathlib import Path

import pybind11


def build_native() -> Path:
    cpp_dir = Path(__file__).resolve().parent
    pkg_root = cpp_dir.parent
    src_file = cpp_dir / "superpoly_core.cpp"
    out_dir = pkg_root / "src" / "sage_compendium" / "core"

    ext_suffix = sysconfig.get_config_var("EXT_SUFFIX") or ".so"
    out_file = out_dir / f"_native{ext_suffix}"

    py_inc = sysconfig.get_path("include")
    pb_inc = pybind11.get_include()

    cmd = [
        "g++",
        "-O3",
        "-std=c++20",
        "-shared",
        "-fPIC",
        "-fvisibility=hidden",
        "-Wall",
        "-Wextra",
        "-Wpedantic",
        f"-I{py_inc}",
        f"-I{pb_inc}",
        str(src_file),
        "-o",
        str(out_file),
    ]

    print("Compiling sage_compendium.core._native:")
    print(" ", " ".join(cmd))
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, check=False, capture_output=True, text=True)
    dt = time.perf_counter() - t0

    if proc.stdout:
        print(proc.stdout, end="")
    if proc.stderr:
        print(proc.stderr, file=sys.stderr, end="")
    if proc.returncode != 0:
        raise RuntimeError(f"Compilation failed with exit code {proc.returncode}")

    warn_note = "0 warnings" if not proc.stderr.strip() else "see stderr above"
    print(f"Built {out_file} in {dt:.2f}s ({warn_note}).")

    src_dir = str(pkg_root / "src")
    if src_dir not in sys.path:
        sys.path.insert(0, src_dir)
    importlib.invalidate_caches()
    mod = importlib.import_module("sage_compendium.core._native")
    exported = sorted(name for name in dir(mod) if not name.startswith("_"))
    print(f"Verified import: sage_compendium.core._native ({len(exported)} kernels): {', '.join(exported)}")
    return out_file


if __name__ == "__main__":
    build_native()
