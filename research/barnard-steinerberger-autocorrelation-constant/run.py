#!/usr/bin/env python3
"""Regenerate the upper certificate locally, then check every inequality."""

import argparse
import platform
import ctypes.util
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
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


# The tight schedule has 14 W blocks and 19 A blocks. Some t
# coordinates use one extra decimal place.
TIGHT_STRIPS = [
    (80, 680.3, 682, [34, 39]),
    (88, 677, 680.3, [24, 29, 34, 39]),
    (88, 672, 682, [12, 17]),
    (96, 680.3, 682, [17, 20, 24]),
    (88, 677, 680.3, [17, 20, 24]),
    (80, 680.3, 682, [24, 29, 34]),
    (80, 672, 682, [39, 45, 50]),
    (80, 672, 677, [17, 20, 24, 29, 34, 39]),
    (80, 672, 682, [0, 12]),
    (64, 672, 682, [50, 67, 90, 390]),
    (56, 667, 672, [0, 16, 34]),
    (48, 660, 672, [34, 50, 70, 140]),
    (48, 660, 667, [0, 16, 34]),
    (40, 650, 660, [0, 140]),
    (40, 635, 650, [0, 140]),
    (36, 612, 635, [0, 140]),
    (36, 580, 612, [0, 140]),
]

# Strong schedule. The last 13 W blocks only use phase splits. The
# other 24 also allow splits of the individual radii.
STRONG_STRIPS = [
    (80, 680.4, 682, [29, 34, 39]),
    (80, 679.6, 680.4, [24, 29, 34, 39]),
    (88, 677, 680.4, [16, 20, 24]),
    (96, 680.4, 682, [16, 20, 24]),
    (88, 672, 682, [12, 16]),
    (80, 677, 679.6, [24, 29, 34, 39]),
    (80, 680.4, 682, [24, 29]),
    (80, 672, 682, [39, 45, 50, 58, 67]),
    (80, 672, 677, [16, 20, 24, 29, 34, 39]),
    (80, 672, 682, [0, 12]),
    (64, 672, 682, [67, 90, 390]),
    *[row for row in TIGHT_STRIPS if row[0] < 64],
]

# beta, eta, tangent-radius shift and mesh penalty. Hints only.
TUNING = {
    0: (6, 0.45, 0, 0.16),
    12: (7, 0.6, 0, 0.12),
    16: (8, 0.65, 0.15, 0.15),
    17: (8, 0.6, 0.15, 0.15),
    20: (8, 0.85, 0.7, 0.16),
    24: (7, 0.8, 1, 0.12),
    29: (8, 1, 1.3, 0.13),
    34: (9, 1, 1.8, 0.12),
    39: (9, 1, 2, 0.11),
    45: (9, 1, 1.9, 0.13),
    50: (9, 1, 1.9, 0.13),
    58: (9, 1, 1.9, 0.13),
}
UPPER_EDGE = {
    24: (7, 0.5, 2.8, 0.14),
    29: (7, 0.55, 2.9, 0.12),
    34: (6, 0.45, 2.95, 0.13),
}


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
    target = parser.add_mutually_exclusive_group()
    target.add_argument(
        "--strong",
        action="store_true",
        help="target 0.410395 with 96 frequencies, requires NumPy, SciPy and FFTW3",
    )
    target.add_argument(
        "--tight",
        action="store_true",
        help="target 0.410400 with 96 frequencies, requires NumPy and SciPy",
    )
    args = parser.parse_args()
    height = "0.410395" if args.strong else "0.410400" if args.tight else "0.410420"
    strips = STRONG_STRIPS if args.strong else TIGHT_STRIPS if args.tight else STRIPS
    if args.strong:
        # Locate the versioned shared object on GNU/Linux even when
        # only the FFTW runtime is installed.
        fftw = "-lfftw3"
        if sys.platform.startswith("linux"):
            library = ctypes.util.find_library("fftw3")
            if library and "/" not in library:
                fftw = "-l:" + library

    grids = GRIDS.copy()
    if args.tight or args.strong:
        grids.update({80: 1792, 88: 2304, 96: 2432})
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
            dual = args.strong and n >= 80
            opt = ["-O3", "-ffp-contract=off"]
            if dual:
                opt = [
                    "-O3",
                    "-ffast-math",
                    "-fno-finite-math-only",
                    "-fno-math-errno",
                    "-funroll-loops",
                ]
                if args.native and platform.machine() == "x86_64":
                    opt += ["-mprefer-vector-width=512"]
            if args.native:
                opt += ["-march=native"]
            subprocess.run(
                [
                    os.environ.get("CXX", "c++"),
                    "-std=c++20",
                    *opt,
                    f"-DDEG={n}",
                    f"-DGRID={grids[n]}",
                    HERE / ("dual.cpp" if dual else "search.cpp"),
                    *([fftw] if dual else []),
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
                height,
                *[f"{x / 1000:.4f}" for x in (t, s, w, v)],
            ]
            mesh = []
            if n >= 80:
                params = UPPER_EDGE[w] if (n == 80 and t > 680) else TUNING[w]
                path = out.with_suffix(".mesh")
                with path.open("wb") as target:
                    subprocess.run(
                        [
                            sys.executable,
                            "-I",
                            HERE / "mesh.py",
                            str(n),
                            str(grids[n]),
                            *cmd[1:],
                            *map(str, params),
                        ],
                        stdout=target,
                        check=True,
                        env={
                            **os.environ,
                            "OPENBLAS_NUM_THREADS": "1",
                            "OMP_NUM_THREADS": "1",
                        },
                    )
                mesh = [path]
            for variant in range(3):
                with out.open("wb") as f:
                    ret = subprocess.run(
                        [*cmd, str(variant), *mesh],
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
        blocks = [(n, t, s, w, v) for n, t, s, ws in strips for w, v in zip(ws, ws[1:])]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(compile_one, sorted(grids, reverse=True)))
            outputs = list(pool.map(search, blocks))
        for checker in ["check.py", "arb_check.py"] if args.arb else ["check.py"]:
            subprocess.run(
                [
                    sys.executable,
                    "-I",
                    HERE / checker,
                    "-j",
                    str(args.jobs),
                    *(
                        ["--strong"]
                        if args.strong
                        else ["--tight"]
                        if args.tight
                        else []
                    ),
                    *outputs,
                ],
                check=True,
            )
        if args.keep is not None:
            with args.keep.open("xb") as dest:
                for part in outputs:
                    with part.open("rb") as f:
                        shutil.copyfileobj(f, dest)
        report("All requested checks passed.")


if __name__ == "__main__":
    main()
