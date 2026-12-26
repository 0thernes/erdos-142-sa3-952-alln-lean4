#!/usr/bin/env python3
"""Independent exact-arithmetic verification oracle for Point 26 (All-N SA_3(H_3(N)) >= 952/2475).

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
SPDX-License-Identifier: Apache-2.0
"""
from __future__ import annotations

import argparse
import functools
import itertools
import subprocess
import json
import math
import re
from datetime import datetime
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


# Independent integer evaluator of the tables in SA3AllN/SA3Defs.lean.
# Site gaps are positive. Normalize by their gcd and identify a pattern
# with its reversal. Tags 7, 8 and 9 affect the generic-face exception.
TRIPLES = {(1, 1): 0, (1, 2): 4, (1, 3): 5, (1, 7): 6,
           (1, 6): 7, (3, 4): 8, (2, 7): 9}
TRIPLE_WEIGHTS = {0: 0, 3: 1236, 4: 2376, 5: 1408, 6: 1936,
                  7: 1172, 8: 1172, 9: 1140}
FACE_WEIGHTS = {
    (2, 0, 0): 872, (2, 1, 0): 968, (1, 2, 0): 364,
    (1, 1, 0): 364, (2, 2, 0): 1320, (1, 0, 1): 672,
    (0, 2, 0): 88, (0, 1, 1): 88, (0, 0, 2): 968,
    (1, 0, 0): 364, (0, 1, 0): 88, (0, 0, 1): 88, (0, 0, 0): 88,
}
SPECIAL_GAPS = {(1, 3, 2): 88, (2, 1, 5): 88, (2, 4, 3): 572,
                (2, 1, 6): 568, (1, 2, 4): 808, (1, 2, 6): 1024, (3, 1, 8): 212}


def normalized(gaps):
    divisor = math.gcd(*gaps)
    reduced = tuple(g // divisor for g in gaps)
    return min(reduced, reduced[::-1])


def triple(a, b, c):
    return TRIPLES.get(normalized((b-a, c-b)), 3)


def quad_weight(a, b, c, d):
    faces = [triple(*t) for t in itertools.combinations((a, b, c, d), 3)]
    if 0 in faces:
        return 0
    if faces.count(4) == 1 and faces.count(3) == 3:
        return 212
    gaps = normalized((b-a, c-b, d-c))
    counts = tuple(faces.count(tag) for tag in (4, 5, 6))
    return SPECIAL_GAPS.get(gaps, FACE_WEIGHTS.get(counts, 0))


@functools.lru_cache(maxsize=4096)
def y952(S: frozenset[int]) -> int:
    sites = sorted(S)
    if len(sites) <= 2:
        return (49500, 19040, 5948)[len(sites)]
    if len(sites) == 3:
        return TRIPLE_WEIGHTS[triple(*sites)]
    if len(sites) == 4:
        return quad_weight(*sites)
    raise ValueError("Moment outside degree four")


def compare_lean():
    """Check the full table used in the finite scan against the pinned Lean definition."""
    program = """
import SA3AllN.SA3Defs
#eval show IO Unit from do
  for mask in [:4096] do
    let sites := (List.range 12).filter fun i => mask.testBit i
    if sites.length <= 4 then
      IO.println s!"{mask} {SA3AllN.y952 sites}"
"""
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=ROOT,
        input=program, text=True, encoding="utf-8", capture_output=True
    )
    require(proc.returncode == 0, proc.stdout + proc.stderr)
    actual = proc.stdout.splitlines()
    expected = []
    for mask in range(1 << 12):
        if mask.bit_count() <= 4:
            S = frozenset(i for i in range(12) if mask & (1 << i))
            expected.append(f"{mask} {y952(S)}")
    require(len(actual) == len(expected) == 794, f"Unexpected table size {len(actual)}")
    for got, want in zip(actual, expected):
        require(got == want, f"Lean returned {got!r}, expected {want!r}")
    print("All 794 set moments agree with Lean for degrees zero through four on 12 sites.")


def brute_force_small_N(max_n: int = 12) -> dict:
    """Enumerate disjoint literal sets and all 3-AP lifts on each interval."""

    def sa_atom(I: frozenset[int], J: frozenset[int]) -> int:
        total = 0
        J_list = list(J)
        for r in range(len(J_list) + 1):
            sign = 1 if r % 2 == 0 else -1
            for sub in itertools.combinations(J_list, r):
                total += sign * y952(I | frozenset(sub))
        return total

    def sa_atom_mul_x(I: frozenset[int], J: frozenset[int], e: int) -> int:
        if e in I:
            return sa_atom(I, J)
        if e in J:
            return 0
        return sa_atom(I | {e}, J)

    total_atoms = 0
    total_lifts = 0
    min_atom = 10**9
    min_lift = 10**9
    tight_zero_atoms = 0
    tight_zero_lifts = 0

    for N in range(1, max_n + 1):
        # Singleton sum check
        require(sum(y952(frozenset([x])) for x in range(N)) == 19040 * N, "Singleton sum")
        require(Fraction(19040, 49500) == Fraction(952, 2475), "Density")
        require(Fraction(952, 2475) - Fraction(3, 8) == Fraction(191, 19800), "Margin")
        # All atoms |S| <= 4
        for sz in range(min(4, N) + 1):
            for S in itertools.combinations(range(N), sz):
                S_set = frozenset(S)
                for mask in range(1 << sz):
                    I = frozenset(S[i] for i in range(sz) if (mask >> i) & 1)
                    J = S_set - I
                    val = sa_atom(I, J)
                    require(val >= 0, f"Negative atom at N={N}, I={I}, J={J}: {val}")
                    total_atoms += 1
                    min_atom = min(min_atom, val)
                    if val == 0:
                        tight_zero_atoms += 1
        # All 3-AP lifts for |I|+|J| <= 3
        aps = [(a, d) for a in range(N) for d in range(1, N) if a + 2 * d < N]
        for sz in range(min(3, N) + 1):
            for S in itertools.combinations(range(N), sz):
                S_set = frozenset(S)
                for mask in range(1 << sz):
                    I = frozenset(S[i] for i in range(sz) if (mask >> i) & 1)
                    J = S_set - I
                    base = 2 * sa_atom(I, J)
                    for a, d in aps:
                        val = base - (
                            sa_atom_mul_x(I, J, a)
                            + sa_atom_mul_x(I, J, a + d)
                            + sa_atom_mul_x(I, J, a + 2 * d)
                        )
                        require(val >= 0, f"Negative lift at N={N}, AP=({a},{d}), I={I}, J={J}: {val}")
                        total_lifts += 1
                        min_lift = min(min_lift, val)
                        if val == 0:
                            tight_zero_lifts += 1

    return {
        "max_N_exhaustive": max_n,
        "total_atoms_checked": total_atoms,
        "total_lifts_checked": total_lifts,
        "min_atom": min_atom,
        "min_lift": min_lift,
        "tight_zero_atoms": tight_zero_atoms,
        "tight_zero_lifts": tight_zero_lifts,
        "exact_density": "952/2475",
        "margin_above_3_8": "191/19800",
    }


def scan_lean_hygiene() -> dict:
    forbidden = [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"\bnative_decide\b", "native_decide"),
        (r"\bdecide\s*\+native\b", "decide +native"),
        (r"^\s*axiom\s+", "custom axiom"),
        (r"@\[extern", "@[extern]"),
    ]
    lean_files = sorted(p for p in ROOT.rglob("*.lean") if ".lake" not in p.parts)
    violations = []
    for p in lean_files:
        txt = p.read_text(encoding="utf-8")
        cleaned = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        cleaned = re.sub(r"--[^\n]*", "", cleaned)
        for pat, label in forbidden:
            if re.search(pat, cleaned, flags=re.M):
                violations.append({"file": str(p.relative_to(ROOT)), "token": label})
    require(not violations, f"Lean hygiene violations: {violations}")
    return {"lean_files_scanned": len(lean_files), "violations": 0}


def check_axioms_file() -> dict:
    declarations = re.findall(r"(?m)^#print axioms (\S+)$",
                              (ROOT / "VerifyAxioms.lean").read_text(encoding="utf-8"))
    lines = (ROOT / "AXIOMS.txt").read_text(encoding="utf-8").splitlines()
    require(len(lines) == len(set(declarations)) == len(declarations) == 12,
            "Expected one line for each of the twelve distinct declarations")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name, line in zip(declarations, lines):
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        require(m is not None and name == m[1], f"Wrong declaration or format for {name}")
        axs = m[2].split(", ")
        require(len(set(axs)) == len(axs) and set(axs) <= allowed,
                f"Unknown or duplicate axioms for {name}")
    return {"present": True, "audited_theorems": len(lines), "bad_axioms": 0}


def unique_keys(items):
    data = dict(items)
    require(len(data) == len(items), "Duplicate receipt key")
    return data


def verify_receipt(data, counts, hygiene, axioms):
    expected = {
        "track": "P26_SA3_AllN_Lean4",
        "author": "Alexander Stephen Donahue",
        "orcid": "0009-0006-8168-9648",
        "status": "ALL_PASSED",
        "exhaustive_small_N": counts,
        "lean_hygiene": hygiene,
        "axioms_audit": axioms,
    }
    receipt = json.loads(data, object_pairs_hook=unique_keys)
    require(isinstance(receipt, dict), "Expected a receipt object")
    stamp = receipt.pop("timestamp_utc", None)
    require(isinstance(stamp, str) and re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ", stamp),
            "Missing or malformed UTC timestamp")
    datetime.strptime(stamp, "%Y-%m-%dT%H:%M:%SZ")
    require(json.dumps(receipt, sort_keys=True) == json.dumps(expected, sort_keys=True),
            "The recorded receipt differs from this replay")
    return stamp


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare-lean", action="store_true",
                        help="Check all finite moments using the compiled SA3Defs module")
    args = parser.parse_args()
    if args.compare_lean:
        compare_lean()
    counts = brute_force_small_N()
    hygiene = scan_lean_hygiene()
    axioms = check_axioms_file()
    stamp = verify_receipt((ROOT / "oracle_receipt.json").read_bytes(), counts, hygiene, axioms)
    print(json.dumps(counts, indent=2))
    print(f"Finite replay agrees with the saved receipt from {stamp}.")
    print("The all-N proof and its live axiom report require the separate Lean build.")


if __name__ == "__main__":
    main()
