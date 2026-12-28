#!/usr/bin/env python3
"""Regenerate the upper certificate locally, then check every inequality."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
HEIGHT = "0.410420"
# t and W are in thousandths. Each row partitions a horizontal or vertical strip.
GRIDS = {36: 640, 40: 768, 48: 896, 56: 1280, 64: 1536}
STRIPS = [
    (64, 680, 682, [0, 12, 18, 24, 36, 54, 140]),
    (56, 676, 680, [0, 12, 24, 43, 140]),
    (48, 667, 676, [28, 45, 140]),
    (48, 672, 676, [0, 14, 28]),
    (48, 667, 672, [0, 14, 28]),
    (48, 660, 667, [0, 140]),
    (40, 650, 660, [0, 140]),
    (36, 635, 650, [0, 140]),
    (36, 612, 635, [0, 140]),
    (36, 580, 612, [0, 140]),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", "--jobs", type=int, default=2)
    parser.add_argument(
        "--keep", type=Path, help="save the checked stream to this new file"
    )
    parser.add_argument(
        "--native", action="store_true", help="allow CPU-specific vector instructions"
    )
    parser.add_argument(
        "--arb", action="store_true", help="also run the optional python-flint checker"
    )
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("need at least one worker")
    if args.keep is not None and args.keep.exists():
        parser.error("certificate output already exists")
    start = time.monotonic()

    def report(s):
        print(f"[{time.monotonic() - start:7.1f}s] {s}", flush=True)

    subprocess.run([sys.executable, "-I", HERE / "lower.py"], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)

        def compile_one(n):
            opt = ["-O3", "-ffp-contract=off"]
            if args.native:
                opt += ["-march=native"]
            subprocess.run(
                [
                    os.environ.get("CXX", "c++"),
                    "-std=c++20",
                    *opt,
                    f"-DDEG={n}",
                    f"-DGRID={GRIDS[n]}",
                    HERE / "search.cpp",
                    "-o",
                    folder / f"search{n}",
                ],
                check=True,
            )
            report(f"Compiled search {n}")

        def search(block):
            n, t, s, w, v = block
            out = folder / ("-".join(map(str, block)) + ".tree")
            cmd = [
                folder / f"search{n}",
                HEIGHT,
                *[f"{x / 1000:.3f}" for x in (t, s, w, v)],
            ]
            for variant in range(3):
                with out.open("wb") as f:
                    ret = subprocess.run(
                        [*cmd, str(variant)],
                        stdout=f,
                        stderr=subprocess.PIPE,
                        text=True,
                    )
                report(f"{block} variant {variant} {ret.stderr.strip()}")
                if ret.returncode == 0:
                    return out
            raise RuntimeError(f"No certificate for {block}")

        # A failed search is inconclusive. The checker reads the entire stream
        # and verifies its domain coverage independently of this schedule.
        blocks = [(n, t, s, w, v) for n, t, s, ws in STRIPS for w, v in zip(ws, ws[1:])]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(compile_one, sorted(GRIDS, reverse=True)))
            outputs = list(pool.map(search, blocks))
        for checker in ["check.py", "arb_check.py"] if args.arb else ["check.py"]:
            subprocess.run([sys.executable, "-I", HERE / checker, *outputs], check=True)
        if args.keep is not None:
            with args.keep.open("xb") as dest:
                for part in outputs:
                    with part.open("rb") as f:
                        shutil.copyfileobj(f, dest)
        report("All requested checks passed.")


if __name__ == "__main__":
    main()
