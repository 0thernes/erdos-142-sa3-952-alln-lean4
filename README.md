# An Unconditional All-N Pure-Kernel Lean 4 Proof of the Round-3 Sherali-Adams Lower Bound SA_3(H_3(N)) >= (952/2475) N

- **Author:** Alexander Stephen Donahue (`Alexander S. Donahue`)
- **ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)
- **Affiliation:** Independent Researcher, Spokane, Washington, USA (`0_0@0thernes.art` · [0thernes.art](https://0thernes.art))
- **Toolchain:** Zero-Mathlib Lean `4.35.0` (`leanprover/lean4:v4.35.0`)
- **Licenses:** Apache-2.0 (code), CC-BY-4.0 (preprint & docs)

> **Honest Epistemic Boundary:** **Erdős Problem #142 remains OPEN.** This repository proves an unconditional all-$N$ lower bound on the Round-3 Sherali--Adams LP relaxation $\mathrm{SA}_3(H_3(N)) \ge \frac{952}{2475}N$; it does not establish whether $952/2475$ is the exact asymptotic limit of $\mathrm{SA}_3(H_3(N))/N$ or resolve higher rounds ($r \ge 4$) or Lasserre SDP relaxations. This preprint has not undergone formal peer review; AI-assisted proof engineering and typesetting were used under human direction.

## Main Machine-Checked Theorems

- `SA3AllN.sa3_952_symFeasible_all_N`: For **every** $N \in \mathbb{N}$, the explicit affine-invariant 6-ratio pseudo-distribution `y952` ($D = 49{,}500$) satisfies `SARoundSymFeasible 3 3 N 49500 y952` with exact singleton sum $19{,}040\,N$ (`2475 * sum = 952 * 49500 * N`).
- `SA3AllN.sa3_952_beats_three_eighths_all_N`: For every $N \ge 1$, $8 \sum_{x < N} y_{952}([x]) = 3 \cdot 49500 \cdot N + 3820\,N > 3 \cdot 49500 \cdot N$ (margin $191/19{,}800$ above $3/8$).
- `AdversarialTests.lean`: Positive non-vacuity at $N = 1000$, tight zero witnesses, and negative controls proving `SARoundFeasible` rejects nonzero 3-AP moments and overdensity singletons.

## Verbatim Lean 4 Kernel Axiom Audit (`AXIOMS.txt`)

```text
'SA3AllN.y952_perm' depends on axioms: [propext, Quot.sound]
'SA3AllN.y952_empty' depends on axioms: [propext]
'SA3AllN.y952_singleton' depends on axioms: [propext]
'SA3AllN.y952_sum_all_N' depends on axioms: [propext]
'SA3AllN.y952_all_atoms_nonneg_all_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3AllN.ap_lift_nonneg_of_lift8_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3AllN.lift8_952_overlap_ge1' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3AllN.lift8_disjoint_not000' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3AllN.lift8_disjoint_000' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3AllN.lift8_952_all_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3AllN.sa3_952_symFeasible_all_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'SA3AllN.sa3_952_beats_three_eighths_all_N' depends on axioms: [propext, Quot.sound]
```

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.

## Independent Exact-Arithmetic Oracle (`verify_sa3_allN_oracle.py`)

Brute-forces all `27,624` SA$_3$ atoms ($|I|+|J| \le 4$) and `149,539` Round-3 3-AP lifts ($|I|+|J| \le 3$) across $N = 1 \dots 12$ in exact integer arithmetic (`min_atom = 0`, `min_lift = 0`, `1,621` tight zero atoms, `8,613` tight zero lifts), audits all 26 Lean files (`0` forbidden tokens), and checks `AXIOMS.txt` (`status: ALL_PASSED` in `oracle_receipt.json`).

## Reproduction

Run from the repository root with Bash, Python 3.10 or later, GNU coreutils
and the pinned Lean toolchain. Build the disjoint cases one at a time to
limit peak memory. The final build includes all default targets and both
positive and negative controls.

```bash
sha256sum -c --strict CHECKSUMS.sha256
python3 -B -m unittest -v test_oracle.py
python3 -B verify_sa3_allN_oracle.py
for part in C{0..10}; do
  lake build "+SA3AllN.Disjoint000$part" || exit 1
done
lake build
set -o pipefail
lake env lean VerifyAxioms.lean | diff -u AXIOMS.txt -
python3 -B verify_sa3_allN_oracle.py --compare-lean
```

The Python evaluator uses reduced gaps and a table of exceptional patterns.
It checks the archived counts without rewriting the receipt. The final command
compares all 794 moments for subsets of size at most four on 12 sites with
`SA3AllN.y952`. The finite check does not imply the all-`N` result. That result
requires the Lean proof.

The disjoint edge `(0,4,8)` with negative literals at `(1,3,9)` gives a lift
of exactly zero. The earlier example has slack 4,404. Both values are now
checked by equality in `AdversarialTests.lean`. A single tight constraint
does not establish the optimum of the relaxation.
