# Isolated Non-Pisot Uncaptured Interior Points and Logarithmic Capture Depth in the Binary Collinear Connectedness Locus

Lean 4 and Mathlib formalization answering four parts of Question 8.1 (Section 8, p. 34) of
Bernat Espigule (*"Quadratic integers in the connectedness loci of collinear fractals"*,
[arXiv:2612.00498](https://arxiv.org/abs/2612.00498), November 30, 2026) and the non-quadratic
arithmetic-family logarithmic capture-depth question (Section 7.4, p. 32) of Bernat Espigule and
David Juher (*"Semialgebraic interior layers in root closures of bounded-height integer
polynomials"*, [arXiv:2603.07397](https://arxiv.org/abs/2603.07397), 2026), accompanied by a
self-contained 18-page AMS paper
([`paper/arxiv_2612_00498.pdf`](paper/arxiv_2612_00498.pdf)).

## Mathematical Summary

For `n >= 2` and `c : Complex` with `|c| > 1`, let `E(c, n)` (`collinearAttractor c n`) be the
self-similar attractor with symmetric step-`2` digits `{-n + 1, -n + 3, ..., n - 1}`, let `M_n`
(`connectednessLocus n`) be its connectedness locus, and within the canonical capture lens
`X_n = {c : |c| > 1 and |c|^2 / 2 + |Re c| < n - 1/2}` (`canonicalLens n`) let `Theta_fin(n)`
(`capturedSet n`), `kappa_n` (`captureDepth n`), and
`Upsilon_n = (M_n cap X_n) \ (Theta_fin(n) cup R)` (`uncapturedSet n`) denote the finite
canonical-parallelogram capture locus, minimal capture depth, and non-real uncaptured locus. All
proofs in `Arxiv261200498.lean` compile with zero `sorry` declarations and depend only on the
standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`:

1. **Marked-point connectedness, canonical capture interiority, and general all-`n >= 2`
   coprime-bicycle criterion (Theorems 1.1--1.2).** Membership of `2 * c` in `E(c, 2 * n - 1)`
   implies `c in M_n` for all `n >= 2` and is equivalent for `n = 2`
   (`markedPoint_mem_connectednessLocus_iff`), `Theta_fin(n)` is an open subset of `int(M_n)`
   (`canonicalLens_eq_and_capturedSet_open_subset_interior`), and whenever a parameter `q` in
   `X_n \ R` admits uniform trap avoidance together with a prefix to a hub fixed by two
   prefix-disjoint return cycles of coprime lengths and non-vanishing first-order drift, `q` is an
   isolated point of `Upsilon_n` lying in `int(M_n)` with punctured-disk logarithmic capture depth
   `kappa_n(c) = log(1 / |c - q|) / log |q| + O(1)` and uncountably many marked-point addresses
   (`coprime_bicycle_isolated_uncaptured_interior`).
2. **Irreducible norm-`2` non-Pisot sextic witness in `Upsilon_2 cap int(M_2)` (Theorems
   1.3--1.4).** The monic sextic `f(X) = X^6 + 2 * X^4 + X^3 + X^2 + 2` (`witnessPoly`) is
   irreducible over `Q` and has three non-real conjugate pairs of moduli `|q_*| > sqrt(2)`,
   `|r_1| > 1`, and `|r_2| < 1` (with `q_* = 0.200216244583 + 1.436156925788 * i` rounded to `12`
   places, lying in `X_2 \ R`), so `q_*` is neither a complex Pisot number nor an algebraic unit
   (`witnessPoly_irreducible_and_spectrum`). A `21`-state forward-invariant core separates every
   normalized inverse-branch iterate of `1` from the canonical trap by more than `1/5`, proving
   `q_* notin Theta_fin(2)` (`witnessRoot_trap_separation_and_not_captured`), while coprime return
   cycles of lengths `5` and `8` and an analytic four-parallelogram cover of
   `{33/50 <= |xi| <= 193/200}` prove `c in Theta_fin(2)` and
   `|kappa_2(c) - log(1 / |c - q_*|) / log |q_*|| <= 12` for all `0 < |c - q_*| < 10^{-9}`
   (`witnessRoot_punctured_disk_capture_and_log_depth`).
3. **Height-`1` root separation, zero planar area, fourfold orbit, and scope (Theorem 1.4(c)--(e)).**
   Every root `c` of a nonzero degree-`d` height-`1` integer polynomial obeys
   `|c - q_*| >= 10^{-3} * |q_*|^{-d}` (`witnessRoot_height_one_root_separation`), the
   supercritical binary attractor `E(q_*, 2)` has zero planar Lebesgue measure while `2 * q_*` has
   uncountably many digit addresses in `E(q_*, 3)`
   (`witnessRoot_supercritical_zero_area_and_uncountable_addresses`), and the fourfold orbit
   `{q_*, -q_*, conj(q_*), -conj(q_*)}` gives four distinct isolated non-Pisot points of
   `Upsilon_2 cap int(M_2)` (`uncapturedSet_two_fourfold_orbit`,
   `arxiv_2612_00498_question_8_1_resolution`). Remaining global subquestions of Question 8.1
   (such as countability, algebraicity, and universal isolation across all of
   `Upsilon_n cap int(M_n)`, and complete classification of logarithmic capture-depth parameters)
   remain open.

## Main Declarations

| Declaration | Source | Paper | Description |
| :--- | :--- | :--- | :--- |
| `Arxiv261200498.collinearDigits` | [`Arxiv261200498.lean#L61`](Arxiv261200498.lean#L61) | Section 1.1, Eq. (1) | Symmetric step-`2` digit set `A_m = {-m + 1, -m + 3, ..., m - 1}` |
| `Arxiv261200498.diffDigits` | [`Arxiv261200498.lean#L66`](Arxiv261200498.lean#L66) | Section 1.1, Eq. (4) | Normalized difference digit set `D_n = {d in Z : |d| <= n - 1}` |
| `Arxiv261200498.collinearAttractor` | [`Arxiv261200498.lean#L71`](Arxiv261200498.lean#L71) | Section 1.1, Eq. (2) | Collinear self-similar attractor `E(c, m)` |
| `Arxiv261200498.normDiffAttractor` | [`Arxiv261200498.lean#L77`](Arxiv261200498.lean#L77) | Section 1.1, Eq. (4) | Normalized difference attractor `Delta_c(n)` |
| `Arxiv261200498.connectednessLocus` | [`Arxiv261200498.lean#L83`](Arxiv261200498.lean#L83) | Section 1.1, Eq. (3) | Connectedness locus `M_n` of `E(c, n)` |
| `Arxiv261200498.canonicalLens` | [`Arxiv261200498.lean#L88`](Arxiv261200498.lean#L88) | Section 1.1, Eq. (5) | Canonical capture lens `X_n` |
| `Arxiv261200498.coordL1` | [`Arxiv261200498.lean#L93`](Arxiv261200498.lean#L93) | Section 1.1, Eq. (6) | First parallelogram coordinate `l_1(c, w) = Im(c * w) / Im c` |
| `Arxiv261200498.coordL2` | [`Arxiv261200498.lean#L98`](Arxiv261200498.lean#L98) | Section 1.1, Eq. (6) | Second parallelogram coordinate `l_2(c, w) = Im(c^2 * w) / Im c` |
| `Arxiv261200498.canonicalTrap` | [`Arxiv261200498.lean#L103`](Arxiv261200498.lean#L103) | Section 1.1, Eq. (7) | Normalized open canonical trap `Q_n(c)` |
| `Arxiv261200498.canonicalParallelogram` | [`Arxiv261200498.lean#L109`](Arxiv261200498.lean#L109) | Section 1.1, Eq. (7) | Raw canonical parallelogram `C_n(c) = 2 * c * Q_n(c)` |
| `Arxiv261200498.rawBranchWord` | [`Arxiv261200498.lean#L114`](Arxiv261200498.lean#L114) | Section 1.1, Eq. (8) | Iterated raw inverse-branch word map |
| `Arxiv261200498.invBranchWord` | [`Arxiv261200498.lean#L119`](Arxiv261200498.lean#L119) | Section 1.1, Eq. (8) | Iterated normalized inverse-branch word map `T_{c, u}(w)` |
| `Arxiv261200498.IsCapturedAtDepth` | [`Arxiv261200498.lean#L124`](Arxiv261200498.lean#L124) | Section 1.1, Eq. (9) | Depth-`k` canonical parallelogram capture predicate |
| `Arxiv261200498.capturedSet` | [`Arxiv261200498.lean#L131`](Arxiv261200498.lean#L131) | Section 1.1, Eq. (9) | Finite canonical capture locus `Theta_fin(n)` |
| `Arxiv261200498.captureDepth` | [`Arxiv261200498.lean#L136`](Arxiv261200498.lean#L136) | Section 1.1, Eq. (9) | Minimal canonical capture depth `kappa_n(c)` |
| `Arxiv261200498.uncapturedSet` | [`Arxiv261200498.lean#L141`](Arxiv261200498.lean#L141) | Section 1.1, Eq. (10) | Non-real uncaptured locus `Upsilon_n` |
| `Arxiv261200498.IsComplexPisot` | [`Arxiv261200498.lean#L147`](Arxiv261200498.lean#L147) | Section 1.1 | Complex Pisot algebraic-integer predicate |
| `Arxiv261200498.witnessPoly` | [`Arxiv261200498.lean#L153`](Arxiv261200498.lean#L153) | Theorem 1.3 | Irreducible norm-`2` witness sextic `X^6 + 2 * X^4 + X^3 + X^2 + 2` |
| `Arxiv261200498.IsWitnessRoot` | [`Arxiv261200498.lean#L158`](Arxiv261200498.lean#L158) | Theorem 1.3 | Isolating predicate for the upper-half-plane witness root `q_*` |
| `Arxiv261200498.markedPoint_mem_connectednessLocus_iff` | [`Arxiv261200498.lean#L593`](Arxiv261200498.lean#L593) | Theorem 1.1(a) | Marked-point sufficiency (`n >= 2`) and equivalence (`n = 2`) for `c in M_n` |
| `Arxiv261200498.canonicalLens_eq_and_capturedSet_open_subset_interior` | [`Arxiv261200498.lean#L954`](Arxiv261200498.lean#L954) | Theorem 1.1(b) | Lens identity and openness of `Theta_fin(n) <= int(M_n)` |
| `Arxiv261200498.invBranchDeriv` | [`Arxiv261200498.lean#L1040`](Arxiv261200498.lean#L1040) | Lemma 3.3 | Parameter derivative recursion for `invBranchWord` |
| `Arxiv261200498.coprime_bicycle_isolated_uncaptured_interior` | [`Arxiv261200498.lean#L2421`](Arxiv261200498.lean#L2421) | Theorem 1.2 | General all-`n >= 2` coprime-bicycle isolation and logarithmic depth theorem |
| `Arxiv261200498.witnessPoly_irreducible_and_spectrum` | [`Arxiv261200498.lean#L3396`](Arxiv261200498.lean#L3396) | Theorem 1.3 | Irreducibility, 6-root conjugate spectrum, `q_* in X_2`, and `not IsComplexPisot q_*` |
| `Arxiv261200498.witnessRoot_trap_separation_and_not_captured` | [`Arxiv261200498.lean#L3663`](Arxiv261200498.lean#L3663) | Theorem 1.4(a) | Uniform `> 1/5` trap avoidance (`21`-state core) and `q_* notin Theta_fin(2)` |
| `Arxiv261200498.witnessRoot_punctured_disk_capture_and_log_depth` | [`Arxiv261200498.lean#L4882`](Arxiv261200498.lean#L4882) | Theorem 1.4(b) | Punctured-disk capture, additive-`12` log depth, and isolation on `B(q_*, 10^{-9})` |
| `Arxiv261200498.witnessRoot_height_one_root_separation` | [`Arxiv261200498.lean#L4925`](Arxiv261200498.lean#L4925) | Theorem 1.4(c) | Separation `|c - q_*| >= 10^{-3} * |q_*|^{-d}` from degree-`d` height-`1` roots |
| `Arxiv261200498.witnessRoot_supercritical_zero_area_and_uncountable_addresses` | [`Arxiv261200498.lean#L5005`](Arxiv261200498.lean#L5005) | Theorem 1.4(d) | Supercritical zero planar measure of `E(q_*, 2)` and uncountable addresses at `2 * q_*` |
| `Arxiv261200498.uncapturedSet_two_fourfold_orbit` | [`Arxiv261200498.lean#L5377`](Arxiv261200498.lean#L5377) | Theorem 1.4(e) | Four distinct non-Pisot isolated points `{q_*, -q_*, conj(q_*), -conj(q_*)}` in `Upsilon_2 cap int(M_2)` |
| `Arxiv261200498.arxiv_2612_00498_question_8_1_resolution` | [`Arxiv261200498.lean#L5596`](Arxiv261200498.lean#L5596) | Theorems 1.3--1.4 | Combined four-part resolution of Question 8.1 (`arXiv:2612.00498`, Section 8, p. 34) |

## Repository Layout

- `Arxiv261200498.lean` -- standalone Lean 4 entry point (20 public definitions and 10 exported
  theorems, 5,622 lines over 2 Mathlib imports).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- standalone specification and official
  Lean `comparator` configuration (`enable_nanoda: true`) across all 10 exported theorems.
- `paper/arxiv_2612_00498.tex`, `paper/arxiv_2612_00498.pdf` -- self-contained 18-page AMS paper
  aligned 1-to-1 with all 30 public declarations of `Arxiv261200498.lean`.
- `formalization.yaml` -- Palomar Registry (`v0.4`) metadata manifest
  (<https://submit.palomar-registry.org/>).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `docbuild/` -- pinned
  `leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2` build and documentation configuration.
- `scripts/`, `test/`, `.github/` -- source hygiene, manifest validator, and CI workflows.

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

To verify kernel-level conformance with [`comparator`](https://github.com/leanprover/comparator):

```bash
lake env comparator comparator.json
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the Apache
License, Version 2.0 (`LICENSE`).
