#!/usr/bin/env python3
"""Independent exact-arithmetic verification oracle for Point 26 (All-N SA_3(H_3(N)) >= 952/2475).

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
SPDX-License-Identifier: Apache-2.0
"""
from __future__ import annotations

import itertools
import json
import math
import re
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def load_exact_y952():
    lines = (ROOT / "verify_952_subcases.py").read_text(encoding="utf-8").splitlines()
    i0 = next(i for i, l in enumerate(lines) if l.startswith("TW ="))
    i1 = next(i for i, l in enumerate(lines) if l.startswith("def lift8"))
    ns = {"Fraction": Fraction, "math": math}
    exec("\n".join(lines[i0:i1]), ns)
    return ns["TW"], ns["tri_cls"], ns["quad_w"]


def brute_force_small_N(TW, tri_cls, quad_w, max_n: int = 12) -> dict:
    """Directly verify EVERY SA_3 atom (|I|+|J|<=4) and EVERY 3-AP lift (|I|+|J|<=3) for N=1..max_n."""
    D = 49500
    W1 = 19040
    W2 = 5948

    def y952(S: frozenset[int]) -> int:
        k = len(S)
        if k == 0:
            return D
        if k == 1:
            return W1
        if k == 2:
            return W2
        pts = sorted(S)
        if k == 3:
            return TW[tri_cls(pts[0], pts[1], pts[2])]
        if k == 4:
            return quad_w(pts[0], pts[1], pts[2], pts[3])
        raise ValueError(f"Unsupported subset size {k}")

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
        assert sum(y952(frozenset([x])) for x in range(N)) == 19040 * N
        assert Fraction(19040, 49500) == Fraction(952, 2475)
        assert Fraction(952, 2475) - Fraction(3, 8) == Fraction(191, 19800)
        # All atoms |S| <= 4
        for sz in range(min(4, N) + 1):
            for S in itertools.combinations(range(N), sz):
                S_set = frozenset(S)
                for mask in range(1 << sz):
                    I = frozenset(S[i] for i in range(sz) if (mask >> i) & 1)
                    J = S_set - I
                    val = sa_atom(I, J)
                    assert val >= 0, f"Negative atom at N={N}, I={I}, J={J}: {val}"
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
                        assert val >= 0, f"Negative lift at N={N}, AP=({a},{d}), I={I}, J={J}: {val}"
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
    assert not violations, f"Lean hygiene violations: {violations}"
    return {"lean_files_scanned": len(lean_files), "violations": 0}


def check_axioms_file() -> dict:
    ax_path = ROOT / "AXIOMS.txt"
    if not ax_path.exists():
        return {"present": False}
    txt = ax_path.read_text(encoding="utf-8")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    theorems = []
    for line in txt.splitlines():
        m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", line.strip())
        if m:
            name = m.group(1)
            axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
            bad = [a for a in axs if a not in allowed]
            assert not bad, f"Forbidden axioms in {name}: {bad}"
            theorems.append({"theorem": name, "axioms": axs})
    assert len(theorems) >= 10, f"Expected >=10 audited theorems in AXIOMS.txt, got {len(theorems)}"
    return {"present": True, "audited_theorems": len(theorems), "bad_axioms": 0}


def main() -> None:
    TW, tri_cls, quad_w = load_exact_y952()
    bf = brute_force_small_N(TW, tri_cls, quad_w, max_n=12)
    hygiene = scan_lean_hygiene()
    axioms = check_axioms_file()
    status = "ALL_PASSED" if axioms.get("present") else "ORACLE_PASSED_AWAITING_AXIOMS"
    receipt = {
        "track": "P26_SA3_AllN_Lean4",
        "author": "Alexander Stephen Donahue",
        "orcid": "0009-0006-8168-9648",
        "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "status": status,
        "exhaustive_small_N": bf,
        "lean_hygiene": hygiene,
        "axioms_audit": axioms,
    }
    (ROOT / "oracle_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(receipt, indent=2))
    assert status == "ALL_PASSED", f"Status is {status}"


if __name__ == "__main__":
    main()
