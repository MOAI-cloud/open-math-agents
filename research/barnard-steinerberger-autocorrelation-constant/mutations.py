#!/usr/bin/env python3
"""Check that the integer and Arb verifiers reject damaged certificates.

Input is a previously verified concatenated proof stream saved by run.py.
Only the small W block starting at t = 0.580 and one A block are needed.
"""

import argparse
import lzma
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def select(path, tight):
    blocks = {}
    reader = lzma.open if path.suffix == ".xz" else open
    with reader(path, "rb") as stream:
        for header in stream:
            config = next(stream)
            kind = config.split()[0]
            use = (kind == b"W" and header.split()[5] == b"580000") or (
                kind == b"A" and tight and kind not in blocks
            )
            if use:
                lines = [header.rstrip(), config.rstrip()]
            for line in stream:
                if use:
                    lines.append(line.rstrip())
                if line.strip() == b"E":
                    break
            if use:
                blocks[kind] = lines
                if b"W" in blocks and (not tight or b"A" in blocks):
                    return blocks
    raise ValueError("the required block(s) were missing")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--strong", action="store_true", help="use the 0.410395 schedule")
    mode.add_argument("--tight", action="store_true", help="use the 0.410400 schedule")
    parser.add_argument("stream", type=Path)
    args = parser.parse_args()
    blocks = select(args.stream, args.strong or args.tight)

    def test(lines, kind, expect, arb_expect="comparison failed"):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "mutated.tree"
            path.write_bytes(b"\n".join(lines))
            for checker in ("check.py", "arb_check.py"):
                cmd = [sys.executable, "-I", HERE / checker]
                if args.strong:
                    cmd.append("--strong")
                elif args.tight:
                    cmd.append("--tight")
                result = subprocess.run([*cmd, path], capture_output=True, timeout=120)
                required = expect if checker == "check.py" else arb_expect
                if result.returncode == 0 or required.encode() not in result.stderr:
                    raise RuntimeError(
                        f"unexpected response to {kind} by {checker}: "
                        f"{result.stderr[-240:]!r}"
                    )
            print(f"Both verifiers rejected {kind}.", flush=True)

    def edit(lines, row, field, value):
        fields = lines[row].split()
        fields[field] = str(value).encode()
        return lines[:row] + [b" ".join(fields)] + lines[row + 1 :]

    w = blocks[b"W"]
    i = next(i for i, line in enumerate(w) if line.startswith(b"L "))
    zero = b"L " + b" ".join([b"0"] * (len(w[i].split()) - 1))
    test(w[:i] + [zero] + w[i + 1 :], "a zero separator", "leaf 1")
    j = next(i for i, line in enumerate(w) if line.startswith(b"S "))
    error = "gap at branch endpoint" if w[j].split()[1] == b"1" else "incomplete circle"
    test(edit(w, j, -1, int(w[j].split()[-1]) - 1), "a missing endpoint", error)
    test(w[:i], "a truncated tree", "missing footer", "unfinished block")
    test(w, "incomplete coverage", "gap at t=")
    test(
        edit(w, 0, 4, int(w[0].split()[4]) - 1), "a changed target", "unexpected target"
    )
    test([], "empty input", "empty proof")
    if args.tight or args.strong:
        block = blocks[b"A"]
        first = block[2].split()
        count = int(first[0])
        test(edit(block, 2, count + 1, -1), "a negative multiplier", "bad power mesh")
        test(edit(block, 2, count, 1), "a short radius mesh", "bad power mesh")
        test(edit(block, 2, 2, int(first[1])), "a repeated radius", "bad grid")
    if args.strong:
        n = int(block[0].split()[1])

        def insert(row):
            return block[:n] + [row] + block[n:]

        test(
            insert(b"R 3 0 500000000 999999999"),
            "an incomplete interval of radii",
            "power gap",
        )
        test(
            insert(b"R 3 0 0 1000000000"),
            "a repeated split point",
            "bad power subinterval",
        )
        test(
            insert(b"R 1 0 100 1000000000"),
            "a radius split at the first mode",
            "bad power index",
        )
        i = next(i for i, line in enumerate(block) if line.startswith(b"D "))
        test(
            edit(block, i + 1, 0, 1),
            "a positive lower multiplier",
            "positive lower multiplier",
        )
        test(
            block[: i + 1] + [b"0"] + block[i + 2 :],
            "incomplete radial weights",
            "malformed power correction",
        )
        bad = [b"D " + b" ".join([b"0"] * (2 * n + 3)), b" ".join([b"0"] * (2 * n - 4))]
        test(block[:i] + bad + block[i + 2 :], "a zero two-line separator", "leaf 1")
    print("All mutation tests passed.")


if __name__ == "__main__":
    main()
