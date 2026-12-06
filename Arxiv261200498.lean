module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

/-!
# Isolated Non-Pisot Uncaptured Interior Points and Logarithmic Capture Depth in `M_2`

We resolve four parts of Question 8.1 of Bernat Espigule (arXiv:2612.00498v1, Section 8,
Question 8.1, p. 34, November 30, 2026) and the companion arithmetic depth-law question of
Bernat Espigule and David Juher (arXiv:2603.07397v2, Section 7.4, p. 31, 2026) on the uncaptured
interior set `Upsilon_n ∩ interior(M_n)` of the connectedness loci `M_n` of collinear self-similar
fractals `E(c, n) = {∑_{k ≥ 0} t_k c^{-k} : t_k ∈ A_n}` with `A_n = {-n + 1, -n + 3, ..., n - 1}`,
in the binary Barnsley-Harrington locus `n = 2`.

For every `n ≥ 3`, Espigule (Theorem C, p. 6) exhibited isolated quadratic-integer points
`q_{n, a} ∈ Upsilon_n ∩ interior(M_n)`, each a complex Pisot number of modulus `√n` whose binary
analogues `q_{2, 1} = (1 + i√7)/2 ∈ ∂X_2` and `q_{2, 0} = i√2 ∈ ∂M_2` miss
`Upsilon_2 ∩ interior(M_2)`. Using the irreducible sextic integer polynomial

  `f(X) = X^6 + 2 X^4 + X^3 + X^2 + 2 ∈ Z[X]`

and its unique root `q_* ≈ 0.200216 + 1.436157 i` with `Re(q_*) > 0` and `Im(q_*) > 1`, we prove
completely from first principles (without unproved assumptions or computational reflection):

1. **Marked-point equivalence and canonical-capture openness** (all `n ≥ 2`, exact iff at `n = 2`):
   `c ∈ M_2 ↔ 2 c ∈ E(c, 3) ↔ 1 ∈ Δ_c`, the quadratic lens identity
   `X_n = {c : 1 < ‖c‖ ∧ ‖c‖^2 + 2 |Re c| < 2 n - 1}`, and openness plus interior inclusion
   `Theta_fin(n) ⊆ interior(M_n) ∩ (X_n \ R)`.
2. **General coprime-bicycle mechanism** (all `n ≥ 2`): any `q ∈ X_n \ R` with strict uniform
   forward-orbit separation from the canonical trap `Q(q)`, an invariant escape region, a prefix
   reaching a state with two distinct-initial-digit return cycles of coprime lengths and nonzero
   transverse parameter derivative, and a positive-margin annular cover into `Q(q)` belongs to
   `Upsilon_n ∩ interior(M_n)`, is isolated in `Upsilon_n`, obeys the logarithmic capture-depth law
   `|kappa_n(c) - log(1 / ‖c - q‖) / log ‖q‖| ≤ C` on a punctured disk around `q`, and admits
   uncountably many marked-point addresses.
3. **Irreducibility, conjugate spectrum, and refutation of the complex-Pisot property**: `f` is
   irreducible over `Z` and `Q` of degree `6` and constant term `2`, and its six complex roots form
   three non-real conjugate pairs of moduli `‖q_*‖ ≈ 1.450046 > √2`, `‖r_1‖ ≈ 1.026560 > 1`, and
   `‖r_2‖ ≈ 0.950055 < 1`. Thus `q_*` is neither a complex Pisot number nor an algebraic unit nor
   an all-conjugates-expanding algebraic integer.
4. **Non-emptiness, isolation, explicit logarithmic capture depth, root separation, zero area, and
   fourfold symmetry at `n = 2`**: via a 21-state forward-invariant escape partition with uniform
   trap gap `> 1/5`, the coprime `{5, 8}` return bicycle at `v = q_*^4 + q_*^2 + q_* - 1`
   (`T_{A, X}(v) - v = X(X^2 - 1) f(X)` and `T_{B, X}(v) - v = X^4(X^2 - 1) f(X)`), and a
   four-parallelogram cover of `{33/50 ≤ ‖ξ‖ ≤ 193/200}`, every `c` with `0 < ‖c - q_*‖ < 10^{-9}`
   lies in `Theta_fin(2)` and satisfies `|kappa_2(c) - log(1 / ‖c - q_*‖) / log ‖q_*‖| ≤ 12`.
   Hence `q_* ∈ Upsilon_2 ∩ interior(M_2)`, `B(q_*, 10^{-9}) ∩ Upsilon_2 = {q_*}`, the symmetric
   orbit `{±q_*, ±conj(q_*)}` gives at least four isolated non-Pisot points in
   `Upsilon_2 ∩ interior(M_2)`, every root `c` of a nonzero degree-`d` height-`1` integer
   polynomial satisfies `10^{-3} ‖q_*‖^{-d} ≤ ‖c - q_*‖`, the binary attractor `E(q_*, 2)` has zero
   planar Lebesgue measure, and `2 q_*` has uncountably many addresses in `E(q_*, 3)`.
-/

namespace Arxiv261200498

/-- The symmetric arithmetic progression `A_m = {-m + 1, -m + 3, ..., m - 1}` of `m` collinear
digits of step `2` (arXiv:2612.00498v1, Section 1, p. 2). -/
def collinearDigits (m : ℕ) : Set ℤ :=
  {t : ℤ | ∃ j : ℕ, j < m ∧ t = -(m : ℤ) + 1 + 2 * (j : ℤ)}

/-- The normalized difference-digit alphabet `D_n = {-n + 1, ..., n - 1}` satisfying
`A_{2n - 1} = 2 D_n` for `n ≥ 1` (arXiv:2612.00498v1, Section 1, p. 2 and Section 2.1, p. 11). -/
def diffDigits (n : ℕ) : Set ℤ :=
  {d : ℤ | |d| ≤ (n : ℤ) - 1}

/-- The collinear self-similar attractor `E(c, m) = {∑_{k ≥ 0} t_k c^{-k} : t_k ∈ A_m}` in `ℂ`
(arXiv:2612.00498v1, Section 1, p. 2). -/
def collinearAttractor (c : ℂ) (m : ℕ) : Set ℂ :=
  {z : ℂ | ∃ t : ℕ → ℤ, (∀ k : ℕ, t k ∈ collinearDigits m) ∧
    HasSum (fun k : ℕ => (t k : ℂ) * c⁻¹ ^ k) z}

/-- The normalized difference attractor `Δ_c = {∑_{k ≥ 0} ε_k c^{-(k + 1)} : ε_k ∈ D_n}` equal to
`E(c, 2n - 1) / (2c)` (arXiv:2612.00498v1, Section 2.1, p. 11). -/
def normDiffAttractor (c : ℂ) (n : ℕ) : Set ℂ :=
  {w : ℂ | ∃ e : ℕ → ℤ, (∀ k : ℕ, e k ∈ diffDigits n) ∧
    HasSum (fun k : ℕ => (e k : ℂ) * c⁻¹ ^ (k + 1)) w}

/-- The connectedness locus `M_n = {c ∈ ℂ : 1 < ‖c‖ ∧ E(c, n) is connected}`
(arXiv:2612.00498v1, Section 1, p. 2). -/
def connectednessLocus (n : ℕ) : Set ℂ :=
  {c : ℂ | 1 < ‖c‖ ∧ IsConnected (collinearAttractor c n)}

/-- The canonical lens `X_n = {c ∈ ℂ : 1 < ‖c‖ ∧ ‖c - 1‖ < √(2n) ∧ ‖c + 1‖ < √(2n)}`
(arXiv:2612.00498v1, Section 1.2, p. 6 and Section 2.3, p. 12). -/
def canonicalLens (n : ℕ) : Set ℂ :=
  {c : ℂ | 1 < ‖c‖ ∧ ‖c - 1‖ < Real.sqrt (2 * (n : ℝ)) ∧ ‖c + 1‖ < Real.sqrt (2 * (n : ℝ))}

/-- First canonical real-linear coordinate `ℓ_1(w) = Im(c w) / Im(c)` for non-real `c ∈ ℂ`
(arXiv:2612.00498v1, Section 2.2, p. 12). -/
noncomputable def coordL1 (c w : ℂ) : ℝ :=
  (c * w).im / c.im

/-- Second canonical real-linear coordinate `ℓ_2(w) = Im(c^2 w) / Im(c)` for non-real `c ∈ ℂ`
(arXiv:2612.00498v1, Section 2.2, p. 12). -/
noncomputable def coordL2 (c w : ℂ) : ℝ :=
  (c ^ 2 * w).im / c.im

/-- The normalized open canonical trap parallelogram `Q(c)` for level `n`
(arXiv:2612.00498v1, Section 2.3, p. 12). -/
def canonicalTrap (n : ℕ) (c : ℂ) : Set ℂ :=
  {w : ℂ | |coordL2 c w| < (n : ℝ) - 1 / 2 ∧
    |coordL1 c w| < ((n : ℝ) - 1 / 2 - |c.re|) / ‖c‖ ^ 2}

/-- The open canonical parallelogram `C(c) = 2 c Q(c)` inside `E(c, 2n - 1)` for non-real `c ∈ X_n`
(arXiv:2612.00498v1, Section 1.2, p. 6 and Section 2.3, p. 12). -/
def canonicalParallelogram (n : ℕ) (c : ℂ) : Set ℂ :=
  {z : ℂ | ∃ w ∈ canonicalTrap n c, z = 2 * c * w}

/-- Finite composition of raw inverse branches `z ↦ c (z - t)` along a digit word `u`
(arXiv:2612.00498v1, Section 1.2, p. 6). -/
def rawBranchWord (c : ℂ) (u : List ℤ) (z : ℂ) : ℂ :=
  u.foldl (fun acc t => c * (acc - (t : ℂ))) z

/-- Finite composition `T_u(w) = T_{ε_k} ∘ ... ∘ T_{ε_1}(w)` of normalized inverse branches
`T_ε(w) = c w - ε` along a word `u = [ε_1, ..., ε_k]` (arXiv:2612.00498v1, Section 2.1, p. 11). -/
def invBranchWord (c : ℂ) (u : List ℤ) (w : ℂ) : ℂ :=
  u.foldl (fun acc e => c * acc - (e : ℂ)) w

/-- Canonical capture of `c ∈ X_n \ ℝ` by a word of length `k` in `A_{2n - 1}` sending the marked
point `2 c` into `C(c)` (arXiv:2612.00498v1, Section 1.2, p. 6 and Section 2.3, p. 12). -/
def IsCapturedAtDepth (n : ℕ) (c : ℂ) (k : ℕ) : Prop :=
  c ∈ canonicalLens n ∧ c.im ≠ 0 ∧ ∃ u : List ℤ, u.length = k ∧
    (∀ t ∈ u, t ∈ collinearDigits (2 * n - 1)) ∧
    rawBranchWord c u (2 * c) ∈ canonicalParallelogram n c

/-- The captured parameter set `Theta_fin(n) = ⋃_{k ≥ 0} Theta_k(n)`
(arXiv:2612.00498v1, Section 1.2, p. 6 and Section 2.3, p. 12). -/
def capturedSet (n : ℕ) : Set ℂ :=
  {c : ℂ | ∃ k : ℕ, IsCapturedAtDepth n c k}

/-- The least capture depth `kappa_n(c)` for `c ∈ Theta_fin(n)` (taking `0` outside `Theta_fin(n)`)
(arXiv:2612.00498v1, Section 1.2, p. 6 and Section 2.3, p. 12). -/
noncomputable def captureDepth (n : ℕ) (c : ℂ) : ℕ :=
  sInf {k : ℕ | IsCapturedAtDepth n c k}

/-- The uncaptured set `Upsilon_n = (M_n ∩ X_n) \ (Theta_fin(n) ∪ ℝ)`
(arXiv:2612.00498v1, Section 1.3, p. 6 and Section 8, Question 8.1, p. 34). -/
def uncapturedSet (n : ℕ) : Set ℂ :=
  (connectednessLocus n ∩ canonicalLens n) \ (capturedSet n ∪ Set.range Complex.ofReal)

/-- A complex Pisot number: a non-real algebraic integer `c ∈ ℂ` of modulus `‖c‖ > 1` whose Galois
conjugates in `ℂ` other than `c` and `conj(c)` all have modulus strictly less than `1`
(arXiv:2612.00498v1, Section 1.5, p. 8 and Section 8, Question 8.1, p. 34). -/
def IsComplexPisot (c : ℂ) : Prop :=
  c ∉ Set.range Complex.ofReal ∧ IsIntegral ℤ c ∧ 1 < ‖c‖ ∧
    ∀ w : ℂ, Polynomial.aeval w (minpoly ℤ c) = 0 → w ≠ c → w ≠ starRingEnd ℂ c → ‖w‖ < 1

/-- The explicit irreducible sextic witness polynomial `f(X) = X^6 + 2 X^4 + X^3 + X^2 + 2 ∈ ℤ[X]`
whose root `q_* ≈ 0.200216 + 1.436157 i` lies in `Upsilon_2 ∩ interior(M_2)`. -/
noncomputable def witnessPoly : Polynomial ℤ :=
  Polynomial.X ^ 6 + 2 * Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2

/-- Defining predicate of the first-quadrant witness root `q_*` of `witnessPoly` with `Re > 0` and
`Im > 1`. -/
def IsWitnessRoot (z : ℂ) : Prop :=
  Polynomial.aeval z witnessPoly = 0 ∧ 0 < z.re ∧ 1 < z.im

/-! ### Section 1: Marked-Point Equivalence and Canonical-Capture Openness -/

private theorem mem_range_ofReal_iff (c : ℂ) : c ∈ Set.range Complex.ofReal ↔ c.im = 0 := by
  constructor
  · rintro ⟨r, rfl⟩
    exact Complex.ofReal_im r
  · intro h
    exact ⟨c.re, Complex.ext rfl h.symm⟩

private theorem collinearDigits_two_n_sub_one {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    t ∈ collinearDigits (2 * n - 1) ↔ ∃ d ∈ diffDigits n, t = 2 * d := by
  have hcast : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(j : ℤ) - ((n : ℤ) - 1), ?_, ?_⟩
    · change |(j : ℤ) - ((n : ℤ) - 1)| ≤ (n : ℤ) - 1
      rw [abs_le]
      omega
    · rw [hcast]
      ring
  · rintro ⟨d, hd, rfl⟩
    change |d| ≤ (n : ℤ) - 1 at hd
    rw [abs_le] at hd
    refine ⟨(d + ((n : ℤ) - 1)).toNat, ?_, ?_⟩
    · omega
    · rw [hcast]
      omega

private theorem collinearDigits_sub_eq {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    t ∈ collinearDigits (2 * n - 1) ↔
      ∃ a ∈ collinearDigits n, ∃ b ∈ collinearDigits n, t = a - b := by
  rw [collinearDigits_two_n_sub_one hn]
  constructor
  · rintro ⟨d, hd, rfl⟩
    change |d| ≤ (n : ℤ) - 1 at hd
    rw [abs_le] at hd
    by_cases h0 : 0 ≤ d
    · refine ⟨-(n : ℤ) + 1 + 2 * (d.toNat : ℤ), ⟨d.toNat, by omega, rfl⟩,
        -(n : ℤ) + 1 + 2 * ((0 : ℕ) : ℤ), ⟨0, by omega, rfl⟩, ?_⟩
      have hd' : (d.toNat : ℤ) = d := Int.toNat_of_nonneg h0
      rw [hd']
      ring
    · refine ⟨-(n : ℤ) + 1 + 2 * ((0 : ℕ) : ℤ), ⟨0, by omega, rfl⟩,
        -(n : ℤ) + 1 + 2 * ((-d).toNat : ℤ), ⟨(-d).toNat, by omega, rfl⟩, ?_⟩
      have hd' : ((-d).toNat : ℤ) = -d := Int.toNat_of_nonneg (by omega)
      rw [hd']
      ring
  · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨(i : ℤ) - (j : ℤ), ?_, by ring⟩
    change |(i : ℤ) - (j : ℤ)| ≤ (n : ℤ) - 1
    rw [abs_le]
    omega

private theorem collinearDigits_norm_le {m : ℕ} {t : ℤ} (ht : t ∈ collinearDigits m) :
    ‖(t : ℂ)‖ ≤ (m : ℝ) := by
  rcases ht with ⟨j, hj, rfl⟩
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast (show |-(m : ℤ) + 1 + 2 * (j : ℤ)| ≤ (m : ℤ) by rw [abs_le]; omega)

private theorem diffDigits_norm_le {n : ℕ} {d : ℤ} (hd : d ∈ diffDigits n) :
    ‖(d : ℂ)‖ ≤ (n : ℝ) - 1 := by
  change |d| ≤ (n : ℤ) - 1 at hd
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast hd

private theorem collinearAttractor_summable {c : ℂ} (hc : 1 < ‖c‖) {m : ℕ} {t : ℕ → ℤ}
    (ht : ∀ k : ℕ, t k ∈ collinearDigits m) :
    Summable (fun k : ℕ => (t k : ℂ) * c⁻¹ ^ k) := by
  have hinv : ‖c⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hc
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hinv).mul_left
    (m : ℝ)) (fun k => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (collinearDigits_norm_le (ht k)) (pow_nonneg (norm_nonneg _) k)

private theorem normDiffAttractor_summable {c : ℂ} (hc : 1 < ‖c‖) {n : ℕ} (hn : 1 ≤ n)
    {e : ℕ → ℤ} (he : ∀ k : ℕ, e k ∈ diffDigits n) :
    Summable (fun k : ℕ => (e k : ℂ) * c⁻¹ ^ (k + 1)) := by
  have hinv : ‖c⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hc
  have hn0 : (0 : ℝ) ≤ ((n : ℝ) - 1) * ‖c⁻¹‖ :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) (norm_nonneg _)
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) hinv).mul_left (((n : ℝ) - 1) * ‖c⁻¹‖))
    (fun k => ?_)
  rw [norm_mul, norm_pow, pow_succ', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (diffDigits_norm_le (he k)) (norm_nonneg _))
    (pow_nonneg (norm_nonneg _) k)

private theorem collinearAttractor_norm_le {c : ℂ} (hc : 1 < ‖c‖) {m : ℕ} {z : ℂ}
    (hz : z ∈ collinearAttractor c m) :
    ‖z‖ ≤ (m : ℝ) / (1 - ‖c‖⁻¹) := by
  rcases hz with ⟨t, ht, hsum⟩
  have hinv : ‖c‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
  have hgeom : HasSum (fun k : ℕ => (m : ℝ) * (‖c‖⁻¹) ^ k) ((m : ℝ) * (1 - ‖c‖⁻¹)⁻¹) :=
    (hasSum_geometric_of_lt_one (inv_nonneg.mpr (by linarith only [hc])) hinv).mul_left (m : ℝ)
  rw [← hsum.tsum_eq, div_eq_mul_inv, ← hgeom.tsum_eq]
  refine (norm_tsum_le_tsum_norm (collinearAttractor_summable hc ht).norm).trans ?_
  refine Summable.tsum_le_tsum (fun k => ?_) (collinearAttractor_summable hc ht).norm
    hgeom.summable
  rw [norm_mul, norm_pow, norm_inv]
  exact mul_le_mul_of_nonneg_right (collinearDigits_norm_le (ht k))
    (pow_nonneg (inv_nonneg.mpr (by linarith only [hc])) k)

private theorem collinearAttractor_nonempty (c : ℂ) (hc : 1 < ‖c‖) {m : ℕ} (hm : 1 ≤ m) :
    (collinearAttractor c m).Nonempty := by
  have h0 : -(m : ℤ) + 1 ∈ collinearDigits m := ⟨0, hm, by ring⟩
  have hs := collinearAttractor_summable hc (fun _ : ℕ => h0)
  exact ⟨_, fun _ => -(m : ℤ) + 1, fun _ => h0, hs.hasSum⟩

private theorem hasSum_shift_collinear {c : ℂ} {t : ℕ → ℤ} {z : ℂ}
    (hz : HasSum (fun k : ℕ => (t (k + 1) : ℂ) * c⁻¹ ^ k) z) :
    HasSum (fun k : ℕ => (t k : ℂ) * c⁻¹ ^ k) ((t 0 : ℂ) + c⁻¹ * z) := by
  have h1 : HasSum (fun k : ℕ => (t (k + 1) : ℂ) * c⁻¹ ^ (k + 1)) (c⁻¹ * z) := by
    simpa only [pow_succ', ← mul_assoc, mul_comm c⁻¹] using hz.mul_left c⁻¹
  have h2 : HasSum (fun k : ℕ => (t (k + 1) : ℂ) * c⁻¹ ^ (k + 1))
      (((t 0 : ℂ) + c⁻¹ * z) - ∑ i ∈ Finset.range 1, (t i : ℂ) * c⁻¹ ^ i) := by
    simpa only [Finset.sum_range_one, pow_zero, mul_one, add_sub_cancel_left] using h1
  exact (hasSum_nat_add_iff' 1).mp h2

private theorem collinearAttractor_selfSimilar {c : ℂ} (hc : 1 < ‖c‖) (m : ℕ) (z : ℂ) :
    z ∈ collinearAttractor c m ↔
      ∃ t0 ∈ collinearDigits m, ∃ w ∈ collinearAttractor c m, z = (t0 : ℂ) + c⁻¹ * w := by
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc
    linarith only [hc]
  constructor
  · rintro ⟨t, ht, hsum⟩
    have hshift : HasSum (fun k : ℕ => (t (k + 1) : ℂ) * c⁻¹ ^ (k + 1)) (z - (t 0 : ℂ)) := by
      have h1 := (hasSum_nat_add_iff' 1).mpr hsum
      simpa only [Finset.sum_range_one, pow_zero, mul_one] using h1
    have hw : HasSum (fun k : ℕ => (t (k + 1) : ℂ) * c⁻¹ ^ k) (c * (z - (t 0 : ℂ))) := by
      have h2 := hshift.mul_left c
      refine h2.congr_fun (fun k => ?_)
      rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_comm c (t (k + 1) : ℂ),
        mul_assoc (t (k + 1) : ℂ), mul_inv_cancel₀ hc0, mul_one]
    refine ⟨t 0, ht 0, c * (z - (t 0 : ℂ)), ⟨fun k => t (k + 1), fun k => ht (k + 1), hw⟩, ?_⟩
    rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul, add_sub_cancel]
  · rintro ⟨t0, ht0, w, ⟨tw, htw, hw⟩, rfl⟩
    let t : ℕ → ℤ := fun k => Nat.casesOn k t0 tw
    refine ⟨t, fun k => by cases k <;> [exact ht0; exact htw _], ?_⟩
    exact hasSum_shift_collinear hw

private theorem collinearAttractor_isCompact {c : ℂ} (hc : 1 < ‖c‖) {m : ℕ} (hm : 1 ≤ m) :
    IsCompact (collinearAttractor c m) := by
  let α : Type := ℕ → Fin m
  let digit : Fin m → ℤ := fun j => -(m : ℤ) + 1 + 2 * (j.1 : ℤ)
  have hdig : ∀ j : Fin m, digit j ∈ collinearDigits m := fun j => ⟨j.1, j.2, rfl⟩
  let φ : α → ℂ := fun s => ∑' k : ℕ, (digit (s k) : ℂ) * c⁻¹ ^ k
  have hinv : ‖c⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hc
  have hcont : Continuous φ := by
    refine continuous_tsum (fun k => ?_)
      ((summable_geometric_of_lt_one (norm_nonneg _) hinv).mul_left (m : ℝ)) (fun k s => ?_)
    · have hd_cont : Continuous (fun j : Fin m => (digit j : ℂ)) := continuous_of_discreteTopology
      exact (hd_cont.comp (continuous_apply k)).mul continuous_const
    · rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (collinearDigits_norm_le (hdig (s k)))
        (pow_nonneg (norm_nonneg _) k)
  have hrange : Set.range φ = collinearAttractor c m := by
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨fun k => digit (s k), fun k => hdig (s k),
        (collinearAttractor_summable hc (fun k => hdig (s k))).hasSum⟩
    · rintro ⟨t, ht, hsum⟩
      have hfin : ∀ k : ℕ, ∃ j : Fin m, digit j = t k := by
        intro k
        rcases ht k with ⟨j, hj, heq⟩
        exact ⟨⟨j, hj⟩, heq.symm⟩
      choose s hs using hfin
      refine ⟨s, ?_⟩
      simp only [φ, hs, hsum.tsum_eq]
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [← hrange]
  exact isCompact_range hcont

private noncomputable def cylinderMap (c : ℂ) (w : List ℤ) (z : ℂ) : ℂ :=
  w.foldr (fun t acc => (t : ℂ) + c⁻¹ * acc) z

private theorem cylinderMap_mem {c : ℂ} (hc : 1 < ‖c‖) {m : ℕ} :
    ∀ {w : List ℤ}, (∀ t ∈ w, t ∈ collinearDigits m) →
      ∀ {z : ℂ}, z ∈ collinearAttractor c m → cylinderMap c w z ∈ collinearAttractor c m
  | [], _, _, hz => hz
  | t :: ws, hw, z, hz => by
      rw [collinearAttractor_selfSimilar hc]
      exact ⟨t, hw t List.mem_cons_self, cylinderMap c ws z,
        cylinderMap_mem hc (fun x hx => hw x (List.mem_cons_of_mem t hx)) hz, rfl⟩

private theorem cylinderMap_dist {c : ℂ} (w : List ℤ) (x y : ℂ) :
    dist (cylinderMap c w x) (cylinderMap c w y) = ‖c‖⁻¹ ^ w.length * dist x y := by
  induction w with
  | nil => simp [cylinderMap]
  | cons t ws ih =>
      rw [dist_eq_norm, dist_eq_norm] at ih ⊢
      change ‖((t : ℂ) + c⁻¹ * cylinderMap c ws x) - ((t : ℂ) + c⁻¹ * cylinderMap c ws y)‖ =
        ‖c‖⁻¹ ^ (ws.length + 1) * ‖x - y‖
      rw [show ((t : ℂ) + c⁻¹ * cylinderMap c ws x) - ((t : ℂ) + c⁻¹ * cylinderMap c ws y) =
          c⁻¹ * (cylinderMap c ws x - cylinderMap c ws y) by ring,
        norm_mul, norm_inv, ih, pow_succ', mul_assoc]

private theorem markedPoint_iff_normDiff {c : ℂ} (hc : 1 < ‖c‖) {n : ℕ} (hn : 1 ≤ n) :
    2 * c ∈ collinearAttractor c (2 * n - 1) ↔ (1 : ℂ) ∈ normDiffAttractor c n := by
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc
    linarith only [hc]
  have h2c : (2 : ℂ) * c ≠ 0 := mul_ne_zero two_ne_zero hc0
  constructor
  · rintro ⟨t, ht, hsum⟩
    have hd : ∀ k : ℕ, ∃ e ∈ diffDigits n, t k = 2 * e := fun k =>
      (collinearDigits_two_n_sub_one hn (t k)).mp (ht k)
    choose e he hte using hd
    refine ⟨e, he, ?_⟩
    have h1 := hsum.mul_left (2 * c)⁻¹
    rw [inv_mul_cancel₀ h2c] at h1
    refine h1.congr_fun (fun k => ?_)
    rw [hte k, pow_succ']
    push_cast
    field_simp [hc0]
  · rintro ⟨e, he, hsum⟩
    refine ⟨fun k => 2 * e k,
      fun k => (collinearDigits_two_n_sub_one hn _).mpr ⟨e k, he k, rfl⟩, ?_⟩
    have h1 := hsum.mul_left (2 * c)
    rw [mul_one] at h1
    refine h1.congr_fun (fun k => ?_)
    rw [pow_succ']
    push_cast
    field_simp [hc0]

private theorem collinearAttractor_sub_mem {c : ℂ} (hc : 1 < ‖c‖) {n : ℕ} (hn : 1 ≤ n)
    {z : ℂ} (hz : z ∈ collinearAttractor c (2 * n - 1)) :
    ∃ u ∈ collinearAttractor c n, ∃ v ∈ collinearAttractor c n, z = u - v := by
  rcases hz with ⟨t, ht, hsum⟩
  have hdecomp : ∀ k : ℕ, ∃ a b : ℤ, a ∈ collinearDigits n ∧ b ∈ collinearDigits n ∧
      t k = a - b := by
    intro k
    rcases (collinearDigits_sub_eq hn (t k)).mp (ht k) with ⟨a, ha, b, hb, heq⟩
    exact ⟨a, b, ha, hb, heq⟩
  choose a b ha hb htab using hdecomp
  rcases collinearAttractor_summable hc ha with ⟨ua, hsa⟩
  rcases collinearAttractor_summable hc hb with ⟨vb, hsb⟩
  refine ⟨ua, ⟨a, ha, hsa⟩, vb, ⟨b, hb, hsb⟩, ?_⟩
  have hsub : HasSum (fun k : ℕ => (t k : ℂ) * c⁻¹ ^ k) (ua - vb) := by
    refine (hsa.sub hsb).congr_fun (fun k => ?_)
    rw [htab k, Int.cast_sub, sub_mul]
  exact hsum.unique hsub

private theorem connected_of_markedPoint {c : ℂ} (hc : 1 < ‖c‖) {n : ℕ} (hn : 2 ≤ n)
    (hmp : 2 * c ∈ collinearAttractor c (2 * n - 1)) :
    IsConnected (collinearAttractor c n) := by
  have hn1 : 1 ≤ n := by omega
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc
    linarith only [hc]
  rcases collinearAttractor_sub_mem hc hn1 hmp with ⟨u0, hu0, v0, hv0, huv⟩
  refine ⟨collinearAttractor_nonempty c hc hn1, ?_⟩
  intro U V hU hV hsub hEU hEV
  by_contra hdisj
  have hdisj' : ∀ x ∈ collinearAttractor c n, ¬ (x ∈ U ∧ x ∈ V) := by
    intro x hx ⟨hxU, hxV⟩
    exact hdisj ⟨x, hx, hxU, hxV⟩
  let E := collinearAttractor c n
  have hK : IsCompact E := collinearAttractor_isCompact hc hn1
  have hKU : IsCompact (E \ V) := hK.diff hV
  have hKV : IsCompact (E \ U) := hK.diff hU
  have hEUsub : E \ V = E ∩ U := by
    ext x
    constructor
    · rintro ⟨hx, hxnV⟩
      exact ⟨hx, (hsub hx).resolve_right hxnV⟩
    · rintro ⟨hx, hxU⟩
      exact ⟨hx, fun hxV => hdisj' x hx ⟨hxU, hxV⟩⟩
  have hEVsub : E \ U = E ∩ V := by
    ext x
    constructor
    · rintro ⟨hx, hxnU⟩
      exact ⟨hx, (hsub hx).resolve_left hxnU⟩
    · rintro ⟨hx, hxV⟩
      exact ⟨hx, fun hxU => hdisj' x hx ⟨hxU, hxV⟩⟩
  let fsep : (ℂ × ℂ) → ℝ := fun p => dist p.1 p.2
  have hprod : IsCompact ((E ∩ U) ×ˢ (E ∩ V)) := by
    rw [← hEUsub, ← hEVsub]
    exact hKU.prod hKV
  obtain ⟨⟨p1, p2⟩, ⟨hp1, hp2⟩, hpmin⟩ :=
    hprod.exists_isMinOn (hEU.prod hEV) continuous_dist.continuousOn
  have hε : 0 < dist p1 p2 := dist_pos.mpr (fun heq => by
    rw [heq] at hp1
    exact hdisj' p2 hp2.1 ⟨hp1.2, hp2.2⟩)
  have hpair : ∀ x ∈ E ∩ U, ∀ y ∈ E ∩ V, dist p1 p2 ≤ dist x y :=
    fun x hx y hy => isMinOn_iff.mp hpmin (x, y) ⟨hx, hy⟩
  let d : ℕ → ℤ := fun j => -(n : ℤ) + 1 + 2 * (j : ℤ)
  have hd_mem : ∀ j : ℕ, j < n → d j ∈ collinearDigits n := fun j hj => ⟨j, hj, rfl⟩
  have hsplit : ∀ w : List ℤ, (∀ t ∈ w, t ∈ collinearDigits n) →
      (∃ x ∈ E, cylinderMap c w x ∈ U) → (∃ y ∈ E, cylinderMap c w y ∈ V) →
      ∃ t ∈ collinearDigits n,
        (∃ x ∈ E, cylinderMap c (w ++ [t]) x ∈ U) ∧
        (∃ y ∈ E, cylinderMap c (w ++ [t]) y ∈ V) := by
    intro w hw ⟨xU, hxU, hwxU⟩ ⟨yV, hyV, hwyV⟩
    by_contra hnone
    have hpure : ∀ j : ℕ, j < n →
        (∀ z ∈ E, cylinderMap c (w ++ [d j]) z ∈ U) ∨
        (∀ z ∈ E, cylinderMap c (w ++ [d j]) z ∈ V) := by
      intro j hj
      by_cases hex : ∃ z ∈ E, cylinderMap c (w ++ [d j]) z ∈ U
      · left
        intro z hz
        have hmem : cylinderMap c (w ++ [d j]) z ∈ E :=
          cylinderMap_mem hc (fun t ht => by
            rcases List.mem_append.mp ht with h1 | h2
            · exact hw t h1
            · rw [List.mem_singleton.mp h2]; exact hd_mem j hj) hz
        exact (hsub hmem).resolve_right (fun hzV =>
          hnone ⟨d j, hd_mem j hj, hex, ⟨z, hz, hzV⟩⟩)
      · right
        intro z hz
        have hmem : cylinderMap c (w ++ [d j]) z ∈ E :=
          cylinderMap_mem hc (fun t ht => by
            rcases List.mem_append.mp ht with h1 | h2
            · exact hw t h1
            · rw [List.mem_singleton.mp h2]; exact hd_mem j hj) hz
        exact (hsub hmem).resolve_left (fun hzU => hex ⟨z, hz, hzU⟩)
    have hadj : ∀ j : ℕ, j + 1 < n →
        ((∀ z ∈ E, cylinderMap c (w ++ [d j]) z ∈ U) ↔
         (∀ z ∈ E, cylinderMap c (w ++ [d (j + 1)]) z ∈ U)) := by
      intro j hj
      have heqpt : cylinderMap c (w ++ [d j]) u0 = cylinderMap c (w ++ [d (j + 1)]) v0 := by
        have hbase : (d j : ℂ) + c⁻¹ * u0 = (d (j + 1) : ℂ) + c⁻¹ * v0 := by
          have hdstep : (d (j + 1) : ℂ) = (d j : ℂ) + 2 := by
            simp only [d]
            push_cast
            ring
          have hu0eq : u0 = 2 * c + v0 := eq_add_of_sub_eq huv.symm
          rw [hdstep, hu0eq, mul_add, ← mul_assoc, mul_comm c⁻¹ 2, mul_assoc,
            inv_mul_cancel₀ hc0, mul_one, add_assoc]
        have happ : ∀ u : List ℤ, cylinderMap c (u ++ [d j]) u0 =
            cylinderMap c (u ++ [d (j + 1)]) v0 := by
          intro u
          induction u with
          | nil => exact hbase
          | cons a us ih => exact congrArg (fun z : ℂ => (a : ℂ) + c⁻¹ * z) ih
        exact happ w
      have hmem0 : cylinderMap c (w ++ [d j]) u0 ∈ E :=
        cylinderMap_mem hc (fun t ht => by
          rcases List.mem_append.mp ht with h1 | h2
          · exact hw t h1
          · rw [List.mem_singleton.mp h2]; exact hd_mem j (by omega)) hu0
      constructor
      · intro h0
        refine (hpure (j + 1) hj).resolve_right (fun h1 => ?_)
        have hU0 := h0 u0 hu0
        have hV0 := h1 v0 hv0
        rw [← heqpt] at hV0
        exact hdisj' _ hmem0 ⟨hU0, hV0⟩
      · intro h1
        refine (hpure j (by omega)).resolve_right (fun h0 => ?_)
        have hV0 := h0 u0 hu0
        have hU0 := h1 v0 hv0
        rw [← heqpt] at hU0
        exact hdisj' _ hmem0 ⟨hU0, hV0⟩
    have hall : ∀ j : ℕ, j < n →
        ((∀ z ∈ E, cylinderMap c (w ++ [d 0]) z ∈ U) ↔
         (∀ z ∈ E, cylinderMap c (w ++ [d j]) z ∈ U)) := by
      intro j
      induction j with
      | zero => intro _; exact Iff.rfl
      | succ k ih => exact fun hk => (ih (by omega)).trans (hadj k hk)
    rcases (collinearAttractor_selfSimilar hc n xU).mp hxU with ⟨tx, ⟨jx, hjx, rfl⟩, zx, hzx, rfl⟩
    rcases (collinearAttractor_selfSimilar hc n yV).mp hyV with ⟨ty, ⟨jy, hjy, rfl⟩, zy, hzy, rfl⟩
    have hcx : cylinderMap c (w ++ [d jx]) zx = cylinderMap c w ((d jx : ℂ) + c⁻¹ * zx) := by
      simp [cylinderMap, List.foldr_append]
    have hcy : cylinderMap c (w ++ [d jy]) zy = cylinderMap c w ((d jy : ℂ) + c⁻¹ * zy) := by
      simp [cylinderMap, List.foldr_append]
    have h0U : ∀ z ∈ E, cylinderMap c (w ++ [d 0]) z ∈ U := by
      rw [hall jx hjx]
      refine (hpure jx hjx).resolve_right (fun hV' => ?_)
      have hVzx := hV' zx hzx
      rw [hcx] at hVzx
      exact hdisj' _ (cylinderMap_mem hc hw hxU) ⟨hwxU, hVzx⟩
    have hjyU := ((hall jy hjy).mp h0U) zy hzy
    rw [hcy] at hjyU
    exact hdisj' _ (cylinderMap_mem hc hw hyV) ⟨hjyU, hwyV⟩
  have hseq : ∀ k : ℕ, ∃ w : List ℤ, w.length = k ∧ (∀ t ∈ w, t ∈ collinearDigits n) ∧
      (∃ x ∈ E, cylinderMap c w x ∈ U) ∧ (∃ y ∈ E, cylinderMap c w y ∈ V) := by
    intro k
    induction k with
    | zero =>
        rcases hEU with ⟨x, hxE, hxU⟩
        rcases hEV with ⟨y, hyE, hyV⟩
        exact ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h),
          ⟨x, hxE, hxU⟩, ⟨y, hyE, hyV⟩⟩
    | succ k ih =>
        rcases ih with ⟨w, hlen, hw, hx, hy⟩
        rcases hsplit w hw hx hy with ⟨t, ht, hx', hy'⟩
        refine ⟨w ++ [t], by rw [List.length_append, hlen, List.length_singleton], ?_, hx', hy'⟩
        intro s hs
        rcases List.mem_append.mp hs with h1 | h2
        · exact hw s h1
        · rw [List.mem_singleton.mp h2]; exact ht
  let R : ℝ := 2 * ((n : ℝ) / (1 - ‖c‖⁻¹)) + 1
  have hRpos : 0 < R := by
    have hden : 0 < 1 - ‖c‖⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hc)
    have hq : 0 ≤ (n : ℝ) / (1 - ‖c‖⁻¹) := div_nonneg (Nat.cast_nonneg n) hden.le
    linarith only [hq]
  have hinv : ‖c‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hRpos) hinv
  rcases hseq k with ⟨w, hlen, hw, ⟨x, hxE, hxU⟩, ⟨y, hyE, hyV⟩⟩
  have hle : dist p1 p2 ≤ dist (cylinderMap c w x) (cylinderMap c w y) :=
    hpair _ ⟨cylinderMap_mem hc hw hxE, hxU⟩ _ ⟨cylinderMap_mem hc hw hyE, hyV⟩
  rw [cylinderMap_dist, hlen] at hle
  have hxy : dist x y ≤ R := by
    have h1 := collinearAttractor_norm_le hc hxE
    have h2 := collinearAttractor_norm_le hc hyE
    have h3 : dist x y ≤ ‖x‖ + ‖y‖ := dist_le_norm_add_norm x y
    linarith only [h1, h2, h3]
  have hlt : ‖c‖⁻¹ ^ k * dist x y < dist p1 p2 := by
    calc ‖c‖⁻¹ ^ k * dist x y
        ≤ ‖c‖⁻¹ ^ k * R := mul_le_mul_of_nonneg_left hxy
            (pow_nonneg (inv_nonneg.mpr (by linarith only [hc])) k)
      _ < (dist p1 p2 / R) * R := mul_lt_mul_of_pos_right hk hRpos
      _ = dist p1 p2 := div_mul_cancel₀ _ hRpos.ne'
  linarith only [hle, hlt]

/-- Hata-Bousch marked-point criterion for collinear attractors (arXiv:2612.00498v1, eq. (1.1),
p. 2 and Section 2.1, p. 11): for all `n ≥ 2` and `‖c‖ > 1`, `2 c ∈ E(c, 2n - 1)` is equivalent to
`1 ∈ Δ_c` and implies `c ∈ M_n`; for `n = 2`, `c ∈ M_2 ↔ 2 c ∈ E(c, 3) ↔ 1 ∈ Δ_c`. -/
theorem markedPoint_mem_connectednessLocus_iff :
    (∀ n : ℕ, 2 ≤ n → ∀ c : ℂ, 1 < ‖c‖ →
      ((2 * c ∈ collinearAttractor c (2 * n - 1) ↔ (1 : ℂ) ∈ normDiffAttractor c n) ∧
       (2 * c ∈ collinearAttractor c (2 * n - 1) → c ∈ connectednessLocus n))) ∧
    (∀ c : ℂ, 1 < ‖c‖ →
      (c ∈ connectednessLocus 2 ↔ 2 * c ∈ collinearAttractor c 3)) := by
  refine ⟨fun n hn c hc => ⟨markedPoint_iff_normDiff hc (by omega),
    fun h => ⟨hc, connected_of_markedPoint hc hn h⟩⟩, fun c hc => ?_⟩
  refine ⟨fun ⟨_, hconn⟩ => ?_, fun h => ⟨hc, connected_of_markedPoint hc (by norm_num) h⟩⟩
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc
    linarith only [hc]
  let E := collinearAttractor c 2
  have hK : IsCompact E := collinearAttractor_isCompact hc (by norm_num)
  let fneg : ℂ → ℂ := fun z => (-1 : ℂ) + c⁻¹ * z
  let fpos : ℂ → ℂ := fun z => (1 : ℂ) + c⁻¹ * z
  let A : Set ℂ := fneg '' E
  let B : Set ℂ := fpos '' E
  have hAclosed : IsClosed A := (hK.image (by fun_prop)).isClosed
  have hBclosed : IsClosed B := (hK.image (by fun_prop)).isClosed
  have hcover : E ⊆ A ∪ B := by
    intro z hz
    rcases (collinearAttractor_selfSimilar hc 2 z).mp hz with ⟨t0, ⟨j, hj, rfl⟩, w, hw, rfl⟩
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · left
      refine ⟨w, hw, ?_⟩
      simp only [fneg]
      norm_num
    · right
      refine ⟨w, hw, ?_⟩
      simp only [fpos]
      norm_num
  rcases collinearAttractor_nonempty c hc (m := 2) (by norm_num) with ⟨w0, hw0⟩
  have hEA : (E ∩ A).Nonempty :=
    ⟨fneg w0, (collinearAttractor_selfSimilar hc 2 _).mpr
      ⟨-1, ⟨0, by norm_num, by norm_num⟩, w0, hw0, by simp [fneg]⟩, ⟨w0, hw0, rfl⟩⟩
  have hEB : (E ∩ B).Nonempty :=
    ⟨fpos w0, (collinearAttractor_selfSimilar hc 2 _).mpr
      ⟨1, ⟨1, by norm_num, by norm_num⟩, w0, hw0, by simp [fpos]⟩, ⟨w0, hw0, rfl⟩⟩
  have hinter : (E ∩ (A ∩ B)).Nonempty := by
    by_contra hemp
    have hne : ¬ (E ∩ (Aᶜ ∩ Bᶜ)).Nonempty := by
      rintro ⟨z, hz, hznA, hznB⟩
      exact (hcover hz).elim hznA hznB
    have hsub : E ⊆ Aᶜ ∪ Bᶜ := by
      intro z hz
      by_contra hboth
      rw [Set.mem_union, Set.mem_compl_iff, Set.mem_compl_iff, not_or, not_not, not_not] at hboth
      exact hemp ⟨z, hz, hboth⟩
    have hEAc : (E ∩ Aᶜ).Nonempty := by
      rcases hEB with ⟨z, hzE, hzB⟩
      exact ⟨z, hzE, fun hzA => hemp ⟨z, hzE, hzA, hzB⟩⟩
    have hEBc : (E ∩ Bᶜ).Nonempty := by
      rcases hEA with ⟨z, hzE, hzA⟩
      exact ⟨z, hzE, fun hzB => hemp ⟨z, hzE, hzA, hzB⟩⟩
    exact hne (hconn.2 Aᶜ Bᶜ hAclosed.isOpen_compl hBclosed.isOpen_compl hsub hEAc hEBc)
  rcases hinter with ⟨_, _, ⟨u, ⟨tu, htu, hsu⟩, hequ⟩, ⟨v, ⟨tv, htv, hsv⟩, heqv⟩⟩
  have heq : 2 * c = u - v := by
    have h1 : (-1 : ℂ) + c⁻¹ * u = (1 : ℂ) + c⁻¹ * v := hequ.trans heqv.symm
    have h2 : c⁻¹ * (u - v) = 2 := by
      calc c⁻¹ * (u - v) = ((-1 : ℂ) + c⁻¹ * u) - ((1 : ℂ) + c⁻¹ * v) + 2 := by ring
        _ = 2 := by rw [h1]; ring
    calc 2 * c = c * (c⁻¹ * (u - v)) := by rw [h2, mul_comm]
      _ = u - v := by rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  refine ⟨fun k => tu k - tv k, fun k =>
    (collinearDigits_sub_eq (by norm_num) _).mpr ⟨tu k, htu k, tv k, htv k, rfl⟩, ?_⟩
  rw [heq]
  exact (hsu.sub hsv).congr_fun (fun k => by rw [Int.cast_sub, sub_mul])

private theorem coord_step {c : ℂ} (hy : c.im ≠ 0) (w : ℂ) (e : ℝ) :
    coordL1 c (c * w - (e : ℂ)) = coordL2 c w - e ∧
    coordL2 c (c * w - (e : ℂ)) =
      2 * c.re * coordL1 c (c * w - (e : ℂ)) - ‖c‖ ^ 2 * coordL1 c w := by
  have hnsq : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsq : c ^ 2 = ((2 * c.re : ℝ) : ℂ) * c - ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [hnsq]; apply Complex.ext <;> simp [sq] <;> ring
  constructor
  · simp only [coordL1, coordL2, mul_sub, ← mul_assoc, ← sq, Complex.sub_im]
    have hce : (c * (e : ℂ)).im = c.im * e := by simp
    rw [hce, sub_div, mul_div_cancel_left₀ e hy]
  · set w' : ℂ := c * w - (e : ℂ)
    have h1 : (c ^ 2 * w').im = 2 * c.re * (c * w').im - ‖c‖ ^ 2 * w'.im := by
      rw [hsq, sub_mul, mul_assoc, Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    have h2 : w'.im = (c * w).im := by simp [w']
    simp only [coordL1, coordL2]
    rw [h1, h2, sub_div, mul_div_assoc, mul_div_assoc]

private theorem coord_norm_sq {c : ℂ} (hy : c.im ≠ 0) (w : ℂ) :
    ‖c‖ ^ 2 * ‖w‖ ^ 2 =
      ‖c‖ ^ 2 * coordL1 c w ^ 2 - 2 * c.re * coordL1 c w * coordL2 c w + coordL2 c w ^ 2 := by
  have hc2 : ‖c‖ ^ 2 = c.re * c.re + c.im * c.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hw2 : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hc2, hw2]
  simp only [coordL1, coordL2]
  field_simp [hy]
  simp only [sq, Complex.mul_im, Complex.mul_re]
  ring

private theorem rawBranchWord_conj (c : ℂ) (u : List ℤ) (w : ℂ) :
    rawBranchWord c (u.map (fun d => 2 * d)) (2 * c * w) = 2 * c * invBranchWord c u w := by
  induction u generalizing w with
  | nil => rfl
  | cons d ds ih =>
      change rawBranchWord c (ds.map (fun d => 2 * d)) (c * (2 * c * w - ((2 * d : ℤ) : ℂ))) =
        2 * c * invBranchWord c ds (c * w - (d : ℂ))
      rw [show c * (2 * c * w - ((2 * d : ℤ) : ℂ)) = 2 * c * (c * w - (d : ℂ)) by push_cast; ring]
      exact ih (c * w - (d : ℂ))

private theorem canonicalLens_quad_iff {n : ℕ} (c : ℂ) :
    c ∈ canonicalLens n ↔ 1 < ‖c‖ ∧ ‖c‖ ^ 2 + 2 * |c.re| < 2 * (n : ℝ) - 1 := by
  have hn0 : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
  have hsq_lt : ∀ z : ℂ, ‖z‖ < Real.sqrt (2 * (n : ℝ)) ↔ ‖z‖ ^ 2 < 2 * (n : ℝ) := fun z => by
    constructor
    · intro h
      have h2 := pow_lt_pow_left₀ h (norm_nonneg z) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt hn0] at h2
    · intro h
      rw [← Real.sqrt_sq (norm_nonneg z)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h
  have hm : ‖c - 1‖ ^ 2 = ‖c‖ ^ 2 - 2 * c.re + 1 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  have hp : ‖c + 1‖ ^ 2 = ‖c‖ ^ 2 + 2 * c.re + 1 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]
    ring
  change (1 < ‖c‖ ∧ ‖c - 1‖ < Real.sqrt (2 * (n : ℝ)) ∧ ‖c + 1‖ < Real.sqrt (2 * (n : ℝ))) ↔ _
  rw [hsq_lt, hsq_lt, hm, hp]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    rcases le_total 0 c.re with hr | hr
    · rw [abs_of_nonneg hr]; linarith only [h3]
    · rw [abs_of_nonpos hr]; linarith only [h2]
  · rintro ⟨h1, h2⟩
    have habs := le_abs_self c.re
    have hnabs := neg_le_abs c.re
    exact ⟨h1, by linarith only [h2, hnabs], by linarith only [h2, habs]⟩

private theorem isCapturedAtDepth_norm_iff {n : ℕ} (hn : 1 ≤ n) (c : ℂ) (k : ℕ) :
    IsCapturedAtDepth n c k ↔
      c ∈ canonicalLens n ∧ c.im ≠ 0 ∧ ∃ u : List ℤ, u.length = k ∧
        (∀ d ∈ u, d ∈ diffDigits n) ∧ invBranchWord c u 1 ∈ canonicalTrap n c := by
  constructor
  · rintro ⟨hlens, him, u, hlen, hu, w, hw, heq⟩
    have hc0 : (2 : ℂ) * c ≠ 0 := mul_ne_zero two_ne_zero (fun h => him (by simp [h]))
    have hdiv : ∀ x : ℤ, (∃ d ∈ diffDigits n, x = 2 * d) ↔
        x % 2 = 0 ∧ x / 2 ∈ diffDigits n := by
      intro x
      constructor
      · rintro ⟨d, hd, rfl⟩
        exact ⟨by omega, by rwa [Int.mul_ediv_cancel_left d (by norm_num)]⟩
      · rintro ⟨hmod, hd⟩
        exact ⟨x / 2, hd, by omega⟩
    let v : List ℤ := u.map (fun x => x / 2)
    have huv : v.map (fun d => 2 * d) = u := by
      simp only [v, List.map_map]
      conv_rhs => rw [← List.map_id u]
      refine List.map_congr_left (fun x hx => ?_)
      rcases (collinearDigits_two_n_sub_one hn x).mp (hu x hx) with ⟨d, _, rfl⟩
      change 2 * (2 * d / 2) = 2 * d
      omega
    refine ⟨hlens, him, v, by simp [v, hlen], fun d hd => ?_, ?_⟩
    · rcases List.mem_map.mp hd with ⟨x, hx, rfl⟩
      exact ((hdiv x).mp ((collinearDigits_two_n_sub_one hn x).mp (hu x hx))).2
    · have hconj := rawBranchWord_conj c v 1
      rw [huv, mul_one, heq] at hconj
      rwa [← mul_left_cancel₀ hc0 hconj]
  · rintro ⟨hlens, him, u, hlen, hu, hw⟩
    refine ⟨hlens, him, u.map (fun d => 2 * d), by simp [hlen], fun t ht => ?_,
      invBranchWord c u 1, hw, ?_⟩
    · rcases List.mem_map.mp ht with ⟨d, hd, rfl⟩
      exact (collinearDigits_two_n_sub_one hn _).mpr ⟨d, hu d hd, rfl⟩
    · simpa only [mul_one] using rawBranchWord_conj c u 1

private theorem canonicalTrap_step {n : ℕ} {c : ℂ} (hlens : c ∈ canonicalLens n) (him : c.im ≠ 0)
    {w : ℂ} (hw : w ∈ canonicalTrap n c) :
    ∃ e ∈ diffDigits n, c * w - (e : ℂ) ∈ canonicalTrap n c := by
  rcases (canonicalLens_quad_iff c).mp hlens with ⟨hc1, hquad⟩
  have hc2 : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (by linarith only [hc1])
  set V : ℝ := ((n : ℝ) - 1 / 2 - |c.re|) / ‖c‖ ^ 2
  have hVhalf : 1 / 2 < V := by
    rw [lt_div_iff₀ hc2]
    linarith only [hquad]
  let e : ℤ := ⌊coordL2 c w + 1 / 2⌋
  have hfl1 : (e : ℝ) ≤ coordL2 c w + 1 / 2 := Int.floor_le _
  have hfl2 : coordL2 c w + 1 / 2 < (e : ℝ) + 1 := Int.lt_floor_add_one _
  have hdist : |coordL2 c w - (e : ℝ)| ≤ 1 / 2 := by
    rw [abs_le]
    exact ⟨by linarith only [hfl1], by linarith only [hfl2]⟩
  have he_mem : e ∈ diffDigits n := by
    change |e| ≤ (n : ℤ) - 1
    have h2 : |(e : ℝ)| < (n : ℝ) := by
      have hlt := hw.1
      rw [abs_lt] at hlt ⊢
      exact ⟨by linarith only [hlt.1, hfl2], by linarith only [hlt.2, hfl1]⟩
    rw [← Int.cast_abs] at h2
    have h3 : |e| < (n : ℤ) := by exact_mod_cast h2
    omega
  rcases coord_step him w (e : ℝ) with ⟨hs1, hs2⟩
  rw [Complex.ofReal_intCast] at hs1 hs2
  refine ⟨e, he_mem, ?_, ?_⟩
  · rw [hs2]
    have hl1' : |coordL1 c (c * w - (e : ℂ))| ≤ 1 / 2 := by rwa [hs1]
    have htri : |2 * c.re * coordL1 c (c * w - (e : ℂ)) - ‖c‖ ^ 2 * coordL1 c w| ≤
        2 * |c.re| * |coordL1 c (c * w - (e : ℂ))| + ‖c‖ ^ 2 * |coordL1 c w| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_pos hc2]
    have hm1 : 2 * |c.re| * |coordL1 c (c * w - (e : ℂ))| ≤ |c.re| := by
      have habs : 0 ≤ |c.re| := abs_nonneg _
      nlinarith only [hl1', habs]
    have hm2 : ‖c‖ ^ 2 * |coordL1 c w| < (n : ℝ) - 1 / 2 - |c.re| := by
      have h := mul_lt_mul_of_pos_left hw.2 hc2
      rwa [mul_div_cancel₀ _ hc2.ne'] at h
    linarith only [htri, hm1, hm2]
  · rw [hs1]
    exact lt_of_le_of_lt hdist hVhalf

private theorem invBranchWord_mem_normDiff {n : ℕ} {c : ℂ} (hc : 1 < ‖c‖)
    (u : List ℤ) (hu : ∀ d ∈ u, d ∈ diffDigits n) {w : ℂ}
    (hw : invBranchWord c u w ∈ normDiffAttractor c n) :
    w ∈ normDiffAttractor c n := by
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc
    linarith only [hc]
  induction u generalizing w with
  | nil => exact hw
  | cons d ds ih =>
      have hstep : c * w - (d : ℂ) ∈ normDiffAttractor c n :=
        ih (fun x hx => hu x (List.mem_cons_of_mem d hx)) hw
      rcases hstep with ⟨e, he, hsum⟩
      let e' : ℕ → ℤ := fun k => match k with | 0 => d | m + 1 => e m
      refine ⟨e', fun k => by cases k <;> [exact hu d List.mem_cons_self; exact he _], ?_⟩
      let g : ℕ → ℂ := fun k => ((e' k : ℤ) : ℂ) * c⁻¹ ^ (k + 1)
      have h1 : HasSum (fun k : ℕ => g (k + 1)) (w - ∑ i ∈ Finset.range 1, g i) := by
        have hrhs : c⁻¹ * (c * w - (d : ℂ)) = w - ∑ i ∈ Finset.range 1, g i := by
          simp only [g, Finset.sum_range_one, e', zero_add, pow_one]
          rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul, mul_comm c⁻¹ (d : ℂ)]
        rw [← hrhs]
        refine (hsum.mul_left c⁻¹).congr_fun (fun k => ?_)
        change (e k : ℂ) * c⁻¹ ^ (k + 2) = c⁻¹ * ((e k : ℂ) * c⁻¹ ^ (k + 1))
        rw [pow_succ']; ring
      exact (hasSum_nat_add_iff' (f := g) 1).mp h1

private theorem canonicalTrap_subset_normDiff {n : ℕ} (hn : 2 ≤ n) {c : ℂ}
    (hlens : c ∈ canonicalLens n) (him : c.im ≠ 0) :
    canonicalTrap n c ⊆ normDiffAttractor c n := by
  intro w0 hw0
  have hc1 : 1 < ‖c‖ := hlens.1
  have hc0 : c ≠ 0 := fun h => him (by simp [h])
  have hnext : ∀ p : {z : ℂ // z ∈ canonicalTrap n c},
      ∃ d : ℤ, ∃ q : {z : ℂ // z ∈ canonicalTrap n c},
        d ∈ diffDigits n ∧ q.1 = c * p.1 - (d : ℂ) := by
    intro p
    rcases canonicalTrap_step hlens him p.2 with ⟨d, hd, hq⟩
    exact ⟨d, ⟨c * p.1 - (d : ℂ), hq⟩, hd, rfl⟩
  choose df qf hdf hqf using hnext
  let orb : ℕ → {z : ℂ // z ∈ canonicalTrap n c} := fun k => Nat.rec ⟨w0, hw0⟩ (fun _ => qf) k
  let e : ℕ → ℤ := fun k => df (orb k)
  have he : ∀ k : ℕ, e k ∈ diffDigits n := fun k => hdf (orb k)
  have hsum := (normDiffAttractor_summable hc1 (by omega) he).hasSum
  refine ⟨e, he, ?_⟩
  suffices heq : (∑' k : ℕ, (e k : ℂ) * c⁻¹ ^ (k + 1)) = w0 by
    rwa [← heq]
  have htele : ∀ K : ℕ,
      w0 - (∑ k ∈ Finset.range K, (e k : ℂ) * c⁻¹ ^ (k + 1)) = c⁻¹ ^ K * (orb K).1 := by
    intro K
    induction K with
    | zero => simp [orb]
    | succ K ih =>
        rw [Finset.sum_range_succ, ← sub_sub, ih]
        have hstep : (orb (K + 1)).1 = c * (orb K).1 - (e K : ℂ) := hqf (orb K)
        have hrel : (orb K).1 = c⁻¹ * (orb (K + 1)).1 + (e K : ℂ) * c⁻¹ := by
          rw [hstep, mul_sub, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul, mul_comm c⁻¹,
            sub_add_cancel]
        rw [pow_succ, mul_assoc, hrel]
        ring
  have hbound : ∃ B : ℝ, ∀ p : {z : ℂ // z ∈ canonicalTrap n c}, ‖p.1‖ ≤ B := by
    let V : ℝ := ((n : ℝ) - 1 / 2 - |c.re|) / ‖c‖ ^ 2
    let L : ℝ := (n : ℝ) - 1 / 2
    let M : ℝ := ‖c‖ ^ 2 * V ^ 2 + 2 * |c.re| * V * L + L ^ 2
    have hL : 0 < L := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      simp only [L]; linarith only [this]
    have hV : 0 < V := by
      rcases (canonicalLens_quad_iff c).mp hlens with ⟨_, hq⟩
      exact div_pos (by linarith only [hq, abs_nonneg c.re, sq_nonneg ‖c‖, hc1])
        (sq_pos_of_pos (by linarith only [hc1]))
    refine ⟨Real.sqrt (M / ‖c‖ ^ 2), fun p => ?_⟩
    have hid := coord_norm_sq him p.1
    have h1 : |coordL1 c p.1| ≤ V := p.2.2.le
    have h2 : |coordL2 c p.1| ≤ L := p.2.1.le
    have hsq1 : coordL1 c p.1 ^ 2 ≤ V ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hV])
    have hsq2 : coordL2 c p.1 ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hL])
    have hmid : -2 * c.re * coordL1 c p.1 * coordL2 c p.1 ≤ 2 * |c.re| * V * L := by
      have ha : |-2 * c.re * coordL1 c p.1 * coordL2 c p.1| =
          2 * |c.re| * |coordL1 c p.1| * |coordL2 c p.1| := by
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hb : 2 * |c.re| * |coordL1 c p.1| * |coordL2 c p.1| ≤ 2 * |c.re| * V * L := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (abs_nonneg _)
          (mul_nonneg (by positivity) hV.le)
      exact (le_abs_self _).trans (ha.le.trans hb)
    have hle : ‖p.1‖ ^ 2 ≤ M / ‖c‖ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos (by linarith only [hc1])), mul_comm]
      have h3 : ‖c‖ ^ 2 * coordL1 c p.1 ^ 2 ≤ ‖c‖ ^ 2 * V ^ 2 :=
        mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
      linarith only [hid, h3, hmid, hsq2]
    rw [← Real.sqrt_sq (norm_nonneg p.1)]
    exact Real.sqrt_le_sqrt hle
  rcases hbound with ⟨B, hB⟩
  have hB' : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right B 1)
  by_contra hne
  set err : ℝ := ‖w0 - ∑' k : ℕ, (e k : ℂ) * c⁻¹ ^ (k + 1)‖
  have herr : 0 < err := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have htend := hsum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  rcases htend (err / 2) (half_pos herr) with ⟨K1, hK1⟩
  rcases exists_pow_lt_of_lt_one (div_pos (half_pos herr) hB') (inv_lt_one_of_one_lt₀ hc1) with
    ⟨K2, hK2⟩
  let K := max K1 K2
  have hd1 : ‖(∑ k ∈ Finset.range K, (e k : ℂ) * c⁻¹ ^ (k + 1)) -
      ∑' k : ℕ, (e k : ℂ) * c⁻¹ ^ (k + 1)‖ < err / 2 := by
    simpa only [dist_eq_norm] using hK1 K (le_max_left K1 K2)
  have hd2 : ‖w0 - ∑ k ∈ Finset.range K, (e k : ℂ) * c⁻¹ ^ (k + 1)‖ < err / 2 := by
    rw [htele K, norm_mul, norm_pow, norm_inv]
    have hpow : ‖c‖⁻¹ ^ K ≤ ‖c‖⁻¹ ^ K2 :=
      pow_le_pow_of_le_one (inv_nonneg.mpr (by linarith only [hc1]))
        (inv_le_one_of_one_le₀ hc1.le) (le_max_right K1 K2)
    calc ‖c‖⁻¹ ^ K * ‖(orb K).1‖
        ≤ ‖c‖⁻¹ ^ K2 * max B 1 := mul_le_mul hpow ((hB (orb K)).trans (le_max_left B 1))
            (norm_nonneg _) (pow_nonneg (inv_nonneg.mpr (by linarith only [hc1])) K2)
      _ < (err / 2 / max B 1) * max B 1 := mul_lt_mul_of_pos_right hK2 hB'
      _ = err / 2 := div_mul_cancel₀ _ hB'.ne'
  have htri : err ≤ ‖w0 - ∑ k ∈ Finset.range K, (e k : ℂ) * c⁻¹ ^ (k + 1)‖ +
      ‖(∑ k ∈ Finset.range K, (e k : ℂ) * c⁻¹ ^ (k + 1)) -
        ∑' k : ℕ, (e k : ℂ) * c⁻¹ ^ (k + 1)‖ := by
    simpa only [err, sub_add_sub_cancel] using
      norm_add_le (w0 - ∑ k ∈ Finset.range K, (e k : ℂ) * c⁻¹ ^ (k + 1))
        ((∑ k ∈ Finset.range K, (e k : ℂ) * c⁻¹ ^ (k + 1)) -
          ∑' k : ℕ, (e k : ℂ) * c⁻¹ ^ (k + 1))
  linarith only [htri, hd1, hd2]

private theorem continuous_invBranchWord (u : List ℤ) :
    Continuous (fun p : ℂ × ℂ => invBranchWord p.1 u p.2) := by
  induction u with
  | nil => exact continuous_snd
  | cons d ds ih =>
      exact ih.comp (continuous_fst.prodMk
        ((continuous_fst.mul continuous_snd).sub continuous_const))

/-- Quadratic characterization of the canonical lens `X_n`, normalized capture equivalence,
forward trap inclusion `Q(c) ⊆ Δ_c`, openness of `Theta_fin(n)`, and interior inclusion
`Theta_fin(n) ⊆ interior(M_n) ∩ (X_n \ ℝ)` for all `n ≥ 2`
(arXiv:2612.00498v1, Section 2.3 and Proposition 2.1(a)-(b), pp. 12-13). -/
theorem canonicalLens_eq_and_capturedSet_open_subset_interior (n : ℕ) (hn : 2 ≤ n) :
    canonicalLens n = {c : ℂ | 1 < ‖c‖ ∧ ‖c‖ ^ 2 + 2 * |c.re| < 2 * (n : ℝ) - 1} ∧
    (∀ c : ℂ, ∀ k : ℕ, IsCapturedAtDepth n c k ↔
      c ∈ canonicalLens n ∧ c.im ≠ 0 ∧ ∃ u : List ℤ, u.length = k ∧
        (∀ d ∈ u, d ∈ diffDigits n) ∧ invBranchWord c u 1 ∈ canonicalTrap n c) ∧
    (∀ c ∈ canonicalLens n, c.im ≠ 0 → canonicalTrap n c ⊆ normDiffAttractor c n) ∧
    IsOpen (capturedSet n) ∧
    capturedSet n ⊆
      interior (connectednessLocus n) ∩ (canonicalLens n \ Set.range Complex.ofReal) := by
  have hn1 : 1 ≤ n := by omega
  have hopen_lens : IsOpen (canonicalLens n) := by
    refine (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
        continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_id.add continuous_const)) continuous_const))
  have hopen_word : ∀ u : List ℤ,
      IsOpen {c : ℂ | c ∈ canonicalLens n ∧ c.im ≠ 0 ∧
        invBranchWord c u 1 ∈ canonicalTrap n c} := by
    intro u
    let S0 : Set ℂ := {c : ℂ | c ∈ canonicalLens n ∧ c.im ≠ 0}
    have hS0 : IsOpen S0 :=
      hopen_lens.inter (isOpen_ne_fun Complex.continuous_im continuous_const)
    have hwu : Continuous (fun c : ℂ => invBranchWord c u 1) :=
      (continuous_invBranchWord u).comp (continuous_id.prodMk continuous_const)
    have hc1 : ContinuousOn (fun c : ℂ => |coordL1 c (invBranchWord c u 1)|) S0 := by
      refine continuous_abs.comp_continuousOn
        (ContinuousOn.div ?_ Complex.continuous_im.continuousOn
        (fun c hc => hc.2))
      exact (Complex.continuous_im.comp (continuous_id.mul hwu)).continuousOn
    have hc2 : ContinuousOn (fun c : ℂ => |coordL2 c (invBranchWord c u 1)|) S0 := by
      refine continuous_abs.comp_continuousOn
        (ContinuousOn.div ?_ Complex.continuous_im.continuousOn
        (fun c hc => hc.2))
      exact (Complex.continuous_im.comp ((continuous_pow 2).mul hwu)).continuousOn
    have hV : ContinuousOn (fun c : ℂ => ((n : ℝ) - 1 / 2 - |c.re|) / ‖c‖ ^ 2) S0 := by
      refine ContinuousOn.div ?_ ((continuous_pow 2).comp continuous_norm).continuousOn
        (fun c hc => (sq_pos_of_pos (by linarith only [hc.1.1])).ne')
      exact (continuous_const.sub (continuous_abs.comp Complex.continuous_re)).continuousOn
    rw [Metric.isOpen_iff]
    intro c ⟨hlens, him, htrap2, htrap1⟩
    have hcS0 : c ∈ S0 := ⟨hlens, him⟩
    have hnhds1 : ∀ᶠ z in nhdsWithin c S0,
        |coordL2 z (invBranchWord z u 1)| < (n : ℝ) - 1 / 2 :=
      (hc2 c hcS0).eventually (gt_mem_nhds htrap2)
    have hnhds2 : ∀ᶠ z in nhdsWithin c S0,
        |coordL1 z (invBranchWord z u 1)| < ((n : ℝ) - 1 / 2 - |z.re|) / ‖z‖ ^ 2 :=
      by
        filter_upwards [((hV.sub hc1) c hcS0).eventually (lt_mem_nhds (sub_pos.mpr htrap1))]
          with z hz
        exact sub_pos.mp hz
    have hnhds : ∀ᶠ z in nhds c, z ∈ S0 ∧ invBranchWord z u 1 ∈ canonicalTrap n z := by
      have hS0mem : S0 ∈ nhds c := hS0.mem_nhds hcS0
      have hcomb := hnhds1.and hnhds2
      rw [eventually_nhdsWithin_iff] at hcomb
      filter_upwards [hS0mem, hcomb] with z hz hzc
      exact ⟨hz, (hzc hz).1, (hzc hz).2⟩
    rcases Metric.eventually_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
    exact ⟨ε, hε, fun z hz => ⟨(hball hz).1.1, (hball hz).1.2, (hball hz).2⟩⟩
  have hopen_cap : IsOpen (capturedSet n) := by
    rw [isOpen_iff_forall_mem_open]
    intro c ⟨k, hk⟩
    rcases (isCapturedAtDepth_norm_iff hn1 c k).mp hk with ⟨hlens, him, u, _, hu, hw⟩
    refine ⟨{z : ℂ | z ∈ canonicalLens n ∧ z.im ≠ 0 ∧ invBranchWord z u 1 ∈ canonicalTrap n z},
      ?_, hopen_word u, ⟨hlens, him, hw⟩⟩
    intro z ⟨hzl, hzi, hzw⟩
    exact ⟨u.length, (isCapturedAtDepth_norm_iff hn1 z u.length).mpr
      ⟨hzl, hzi, u, rfl, hu, hzw⟩⟩
  have hsub_M : capturedSet n ⊆ connectednessLocus n := by
    intro c ⟨k, hk⟩
    rcases (isCapturedAtDepth_norm_iff hn1 c k).mp hk with ⟨hlens, him, u, _, hu, hw⟩
    have h1 : (1 : ℂ) ∈ normDiffAttractor c n :=
      invBranchWord_mem_normDiff hlens.1 u hu (canonicalTrap_subset_normDiff hn hlens him hw)
    exact ⟨hlens.1, connected_of_markedPoint hlens.1 hn
      ((markedPoint_iff_normDiff hlens.1 hn1).mpr h1)⟩
  refine ⟨Set.ext (fun c => canonicalLens_quad_iff c),
    fun c k => isCapturedAtDepth_norm_iff hn1 c k,
    fun c hl hi => canonicalTrap_subset_normDiff hn hl hi, hopen_cap, ?_⟩
  intro c hc
  refine ⟨interior_maximal hsub_M hopen_cap hc, ?_⟩
  rcases hc with ⟨k, hlens, him, _⟩
  exact ⟨hlens, fun hr => him ((mem_range_ofReal_iff c).mp hr)⟩

/-! ### Section 2: General Coprime-Bicycle Mechanism for Isolated Uncaptured Interior Points -/

/-- First derivative with respect to `c` at `q` of `c ↦ invBranchWord c u (w(c))`, given
`w(q) = w0` and `w'(q) = dz0`. -/
def invBranchDeriv (q : ℂ) (u : List ℤ) (dz0 : ℂ) (w0 : ℂ) : ℂ :=
  (u.foldl (fun p : ℂ × ℂ => fun e : ℤ => (q * p.1 - (e : ℂ), q * p.2 + p.1)) (w0, dz0)).2

private theorem invBranch_foldl_fst (q : ℂ) (u : List ℤ) (w0 dz0 : ℂ) :
    (u.foldl (fun p : ℂ × ℂ => fun e : ℤ => (q * p.1 - (e : ℂ), q * p.2 + p.1)) (w0, dz0)).1 =
      invBranchWord q u w0 := by
  induction u generalizing w0 dz0 with
  | nil => rfl
  | cons e es ih =>
      simp only [List.foldl_cons, invBranchWord]
      exact ih (q * w0 - (e : ℂ)) (q * dz0 + w0)

private theorem invBranchWord_nil (c : ℂ) (w : ℂ) : invBranchWord c [] w = w := rfl

private theorem invBranchWord_cons (c : ℂ) (e : ℤ) (es : List ℤ) (w : ℂ) :
    invBranchWord c (e :: es) w = invBranchWord c es (c * w - (e : ℂ)) := rfl

private theorem invBranchWord_singleton (c : ℂ) (e : ℤ) (w : ℂ) :
    invBranchWord c [e] w = c * w - (e : ℂ) := rfl

private theorem invBranchWord_append (c : ℂ) (u v : List ℤ) (w : ℂ) :
    invBranchWord c (u ++ v) w = invBranchWord c v (invBranchWord c u w) := by
  induction u generalizing w with
  | nil => rfl
  | cons e es ih => exact ih (c * w - (e : ℂ))

private theorem invBranchDeriv_append (q : ℂ) (u v : List ℤ) (dz0 w0 : ℂ) :
    invBranchDeriv q (u ++ v) dz0 w0 =
      invBranchDeriv q v (invBranchDeriv q u dz0 w0) (invBranchWord q u w0) := by
  let step : ℂ × ℂ → ℤ → ℂ × ℂ := fun acc e => (q * acc.1 - (e : ℂ), q * acc.2 + acc.1)
  have h1 : (u ++ v).foldl step (w0, dz0) = v.foldl step (u.foldl step (w0, dz0)) :=
    List.foldl_append
  have h2 : u.foldl step (w0, dz0) = (invBranchWord q u w0, invBranchDeriv q u dz0 w0) :=
    Prod.ext (invBranch_foldl_fst q u w0 dz0) rfl
  change ((u ++ v).foldl step (w0, dz0)).2 =
    (v.foldl step (invBranchWord q u w0, invBranchDeriv q u dz0 w0)).2
  rw [h1, h2]

private theorem invBranchDeriv_linear (q : ℂ) (u : List ℤ) (dz0 w0 : ℂ) :
    invBranchDeriv q u dz0 w0 = q ^ u.length * dz0 + invBranchDeriv q u 0 w0 := by
  induction u generalizing dz0 w0 with
  | nil => simp [invBranchDeriv]
  | cons e es ih =>
      change invBranchDeriv q es (q * dz0 + w0) (q * w0 - (e : ℂ)) =
        q ^ (es.length + 1) * dz0 + invBranchDeriv q es (q * 0 + w0) (q * w0 - (e : ℂ))
      rw [mul_zero, zero_add, ih (q * dz0 + w0) (q * w0 - (e : ℂ)), ih w0 (q * w0 - (e : ℂ))]
      ring

private def repeatWord (u : List ℤ) : ℕ → List ℤ
  | 0 => []
  | k + 1 => repeatWord u k ++ u

private theorem repeatWord_length (u : List ℤ) (k : ℕ) :
    (repeatWord u k).length = k * u.length := by
  induction k with
  | zero => simp [repeatWord]
  | succ k ih => simp [repeatWord, ih, Nat.succ_mul]

private theorem repeatWord_mem {u : List ℤ} {S : Set ℤ} (hu : ∀ x ∈ u, x ∈ S) :
    ∀ k : ℕ, ∀ x ∈ repeatWord u k, x ∈ S
  | 0, _, hx => False.elim (List.not_mem_nil hx)
  | k + 1, x, hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · exact repeatWord_mem hu k x h1
      · exact hu x h2

private theorem repeatWord_fixed (q : ℂ) (u : List ℤ) (v : ℂ) (hv : invBranchWord q u v = v) :
    ∀ k : ℕ, invBranchWord q (repeatWord u k) v = v
  | 0 => rfl
  | k + 1 => by rw [repeatWord, invBranchWord_append, repeatWord_fixed q u v hv k, hv]

private theorem repeatWord_deriv (q : ℂ) (u : List ℤ) (v : ℂ) (hv : invBranchWord q u v = v)
    (hq : q ^ u.length - 1 ≠ 0) (dz0 : ℂ) (k : ℕ) :
    invBranchDeriv q (repeatWord u k) dz0 v =
      q ^ (k * u.length) * (dz0 + invBranchDeriv q u 0 v / (q ^ u.length - 1)) -
        invBranchDeriv q u 0 v / (q ^ u.length - 1) := by
  set cU : ℂ := invBranchDeriv q u 0 v / (q ^ u.length - 1)
  have hcU : (q ^ u.length - 1) * cU = invBranchDeriv q u 0 v := mul_div_cancel₀ _ hq
  induction k with
  | zero => simp [repeatWord, invBranchDeriv]
  | succ k ih =>
      rw [repeatWord, invBranchDeriv_append, repeatWord_fixed q u v hv k,
        invBranchDeriv_linear, ih, Nat.succ_mul, pow_add]
      calc q ^ u.length * (q ^ (k * u.length) * (dz0 + cU) - cU) + invBranchDeriv q u 0 v
          = q ^ (k * u.length) * q ^ u.length * (dz0 + cU) -
              ((q ^ u.length - 1) * cU + cU) + invBranchDeriv q u 0 v := by ring
        _ = q ^ (k * u.length) * q ^ u.length * (dz0 + cU) - cU := by rw [hcU]; ring

private theorem invBranchWord_taylor_rem (q c : ℂ) (u : List ℤ) (w0 : ℂ) {B : ℝ} (hB : 0 ≤ B)
    (horb : ∀ p s : List ℤ, p ++ s = u → ‖invBranchWord q p w0‖ ≤ B) :
    let M : ℝ := max 1 (max ‖q‖ ‖c‖)
    ‖invBranchDeriv q u 0 w0‖ ≤ (u.length : ℝ) * B * M ^ u.length ∧
    ‖invBranchWord c u w0 - invBranchWord q u w0 - invBranchDeriv q u 0 w0 * (c - q)‖ ≤
      (u.length : ℝ) ^ 2 * B * M ^ u.length * ‖c - q‖ ^ 2 := by
  intro M
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := by linarith only [hM1]
  have hqM : ‖q‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hcM : ‖c‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  suffices hgen : ∀ v : List ℤ, (∃ s : List ℤ, v ++ s = u) →
      ‖invBranchDeriv q v 0 w0‖ ≤ (v.length : ℝ) * B * M ^ v.length ∧
      ‖invBranchWord c v w0 - invBranchWord q v w0 - invBranchDeriv q v 0 w0 * (c - q)‖ ≤
        (v.length : ℝ) ^ 2 * B * M ^ v.length * ‖c - q‖ ^ 2 by
    exact hgen u ⟨[], List.append_nil u⟩
  intro v
  induction v using List.reverseRecOn with
  | nil =>
      intro _
      simp [invBranchWord, invBranchDeriv]
  | append_singleton p e ih =>
      rintro ⟨s, hps⟩
      have hp : ∃ s' : List ℤ, p ++ s' = u := ⟨e :: s, by simpa [List.append_assoc] using hps⟩
      rcases ih hp with ⟨hd, hr⟩
      have hzp : ‖invBranchWord q p w0‖ ≤ B := horb p (e :: s) (by simpa using hps)
      have hlen : ((p ++ [e]).length : ℝ) = (p.length : ℝ) + 1 := by
        simp [List.length_append]
      have hpow : M ^ (p ++ [e]).length = M * M ^ p.length := by
        rw [List.length_append, List.length_singleton, pow_succ']
      have hMp : 0 ≤ M ^ p.length := pow_nonneg hM0 p.length
      have hd_next : invBranchDeriv q (p ++ [e]) 0 w0 =
          q * invBranchDeriv q p 0 w0 + invBranchWord q p w0 := by
        rw [invBranchDeriv_append]
        rfl
      have hr_next : invBranchWord c (p ++ [e]) w0 - invBranchWord q (p ++ [e]) w0 -
          invBranchDeriv q (p ++ [e]) 0 w0 * (c - q) =
          c * (invBranchWord c p w0 - invBranchWord q p w0 -
            invBranchDeriv q p 0 w0 * (c - q)) +
          invBranchDeriv q p 0 w0 * (c - q) ^ 2 := by
        rw [invBranchWord_append, invBranchWord_append, hd_next]
        simp only [invBranchWord_singleton]
        ring
      refine ⟨?_, ?_⟩
      · rw [hd_next, hlen, hpow]
        have h1 : ‖q * invBranchDeriv q p 0 w0 + invBranchWord q p w0‖ ≤
            ‖q‖ * ‖invBranchDeriv q p 0 w0‖ + ‖invBranchWord q p w0‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
        have h2 : ‖q‖ * ‖invBranchDeriv q p 0 w0‖ ≤ M * ((p.length : ℝ) * B * M ^ p.length) :=
          mul_le_mul hqM hd (norm_nonneg _) hM0
        have h3 : B ≤ B * (M * M ^ p.length) :=
          le_mul_of_one_le_right hB (one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ hM1))
        nlinarith only [h1, h2, hzp, h3]
      · rw [hr_next, hlen, hpow]
        have h1 : ‖c * (invBranchWord c p w0 - invBranchWord q p w0 -
              invBranchDeriv q p 0 w0 * (c - q)) + invBranchDeriv q p 0 w0 * (c - q) ^ 2‖ ≤
            ‖c‖ * ‖invBranchWord c p w0 - invBranchWord q p w0 -
              invBranchDeriv q p 0 w0 * (c - q)‖ +
            ‖invBranchDeriv q p 0 w0‖ * ‖c - q‖ ^ 2 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow]
        have h2 : ‖c‖ * ‖invBranchWord c p w0 - invBranchWord q p w0 -
              invBranchDeriv q p 0 w0 * (c - q)‖ ≤
            M * ((p.length : ℝ) ^ 2 * B * M ^ p.length * ‖c - q‖ ^ 2) :=
          mul_le_mul hcM hr (norm_nonneg _) hM0
        have h3 : ‖invBranchDeriv q p 0 w0‖ * ‖c - q‖ ^ 2 ≤
            (p.length : ℝ) * B * (M * M ^ p.length) * ‖c - q‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hpl : 0 ≤ (p.length : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB
          calc ‖invBranchDeriv q p 0 w0‖
              ≤ (p.length : ℝ) * B * M ^ p.length := hd
            _ ≤ (p.length : ℝ) * B * (M * M ^ p.length) :=
                mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hMp hM1) hpl
        have h4 : 0 ≤ ((p.length : ℝ) + 1) * B * (M * M ^ p.length) * ‖c - q‖ ^ 2 := by
          positivity
        linarith only [h1, h2, h3, h4,
          (show M * ((p.length : ℝ) ^ 2 * B * M ^ p.length * ‖c - q‖ ^ 2) +
              (p.length : ℝ) * B * (M * M ^ p.length) * ‖c - q‖ ^ 2 +
              ((p.length : ℝ) + 1) * B * (M * M ^ p.length) * ‖c - q‖ ^ 2 =
              ((p.length : ℝ) + 1) ^ 2 * B * (M * M ^ p.length) * ‖c - q‖ ^ 2 by ring)]

private theorem frobenius_coprime {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hcop : Nat.Coprime p r) :
    ∀ L : ℕ, p * r ≤ L → ∃ a b : ℕ, b < p ∧ L = a * p + b * r := by
  intro L hL
  have hmod : ∃ b : ℕ, b < p ∧ (b * r) % p = L % p := by
    by_cases hp1 : p = 1
    · subst hp1
      exact ⟨0, Nat.zero_lt_one, by omega⟩
    · let g : Fin p → Fin p := fun x => ⟨(x.1 * r) % p, Nat.mod_lt _ (by omega)⟩
      have hinj : Function.Injective g := by
        intro x y hxy
        have h1 : (x.1 * r) % p = (y.1 * r) % p := congrArg Fin.val hxy
        wlog hle : x.1 ≤ y.1 generalizing x y
        · exact (this hxy.symm h1.symm (by omega)).symm
        have hdvd : p ∣ (y.1 - x.1) * r := by
          rw [Nat.sub_mul]
          exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right r hle)).mp h1
        have hdvd2 : p ∣ y.1 - x.1 := hcop.dvd_of_dvd_mul_right hdvd
        have hsub : y.1 - x.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
        exact Fin.ext (by omega)
      obtain ⟨x, hx⟩ := Finite.surjective_of_injective hinj ⟨L % p, Nat.mod_lt _ (by omega)⟩
      exact ⟨x.1, x.2, congrArg Fin.val hx⟩
  rcases hmod with ⟨b, hbp, hbmod⟩
  have hbr : b * r ≤ L := by
    have h1 : b * r < p * r := Nat.mul_lt_mul_of_pos_right hbp (by omega)
    omega
  have hdvd : p ∣ L - b * r := (Nat.modEq_iff_dvd' hbr).mp hbmod
  refine ⟨(L - b * r) / p, b, hbp, ?_⟩
  have hmul : (L - b * r) / p * p = L - b * r := Nat.div_mul_cancel hdvd
  omega

private theorem prefix_orbit_norm_le (q : ℂ) (hq : 1 < ‖q‖) {n : ℕ} (hn : 1 ≤ n)
    (u : List ℤ) (hu : ∀ d ∈ u, d ∈ diffDigits n) (w0 : ℂ) :
    ‖invBranchWord q u w0‖ ≤ (‖w0‖ + ((n : ℝ) - 1) / (‖q‖ - 1)) * ‖q‖ ^ u.length := by
  have hq1 : 0 < ‖q‖ - 1 := sub_pos.mpr hq
  set K : ℝ := ((n : ℝ) - 1) / (‖q‖ - 1)
  have hK : 0 ≤ K := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) hq1.le
  have hKeq : (‖q‖ - 1) * K = (n : ℝ) - 1 := mul_div_cancel₀ _ hq1.ne'
  suffices hstrong : ∀ v : List ℤ, (∀ d ∈ v, d ∈ diffDigits n) →
      ‖invBranchWord q v w0‖ ≤ ‖w0‖ * ‖q‖ ^ v.length + K * (‖q‖ ^ v.length - 1) by
    have h0 := hstrong u hu
    have hid : (‖w0‖ + K) * ‖q‖ ^ u.length =
        ‖w0‖ * ‖q‖ ^ u.length + K * (‖q‖ ^ u.length - 1) + K := by ring
    linarith only [h0, hK, hid]
  intro v
  induction v using List.reverseRecOn with
  | nil => intro _; simp [invBranchWord_nil]
  | append_singleton p e ih =>
      intro hv
      have hp := ih (fun d hd => hv d (List.mem_append_left [e] hd))
      have he : ‖(e : ℂ)‖ ≤ (n : ℝ) - 1 :=
        diffDigits_norm_le (hv e (List.mem_append_right p (List.mem_singleton.mpr rfl)))
      rw [invBranchWord_append, invBranchWord_singleton, List.length_append,
        List.length_singleton, pow_succ]
      have h1 : ‖q * invBranchWord q p w0 - (e : ℂ)‖ ≤
          ‖q‖ * ‖invBranchWord q p w0‖ + ((n : ℝ) - 1) :=
        (norm_sub_le _ _).trans (add_le_add (by rw [norm_mul]) he)
      have h2 := mul_le_mul_of_nonneg_left hp (norm_nonneg q)
      have hid : ‖q‖ * (‖w0‖ * ‖q‖ ^ p.length + K * (‖q‖ ^ p.length - 1)) + (‖q‖ - 1) * K =
          ‖w0‖ * (‖q‖ ^ p.length * ‖q‖) + K * (‖q‖ ^ p.length * ‖q‖ - 1) := by ring
      linarith only [h1, h2, hKeq, hid]

private theorem bicycle_addresses_uncountable {q : ℂ} (hq : 1 < ‖q‖) {n : ℕ} (hn : 2 ≤ n)
    (P0 A B : List ℤ) (hP0 : ∀ d ∈ P0, d ∈ diffDigits n) (hA : ∀ d ∈ A, d ∈ diffDigits n)
    (hB : ∀ d ∈ B, d ∈ diffDigits n) (hAlen : 1 ≤ A.length) (hBlen : 1 ≤ B.length)
    (hdiff : A.headD 0 ≠ B.headD 0)
    (hfixA : invBranchWord q A (invBranchWord q P0 1) = invBranchWord q P0 1)
    (hfixB : invBranchWord q B (invBranchWord q P0 1) = invBranchWord q P0 1) :
    ¬ Set.Countable {t : ℕ → ℤ | (∀ k : ℕ, t k ∈ collinearDigits (2 * n - 1)) ∧
      HasSum (fun k : ℕ => (t k : ℂ) * q⁻¹ ^ k) (2 * q)} := by
  have hn1 : 1 ≤ n := by omega
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, norm_zero] at hq
    linarith only [hq]
  let block : Bool → List ℤ := fun b => if b then A else B
  have hblen : ∀ b : Bool, 1 ≤ (block b).length := fun b => by
    cases b <;> [exact hBlen; exact hAlen]
  let pref : (ℕ → Bool) → ℕ → List ℤ := fun s m =>
    Nat.rec P0 (fun j acc => acc ++ block (s j)) m
  have hpref_len : ∀ s : ℕ → Bool, ∀ k : ℕ, k < (pref s (k + 1)).length := by
    intro s k
    induction k with
    | zero =>
        simp only [pref, List.length_append]
        have := hblen (s 0)
        omega
    | succ k ih =>
        simp only [pref, List.length_append] at ih ⊢
        have := hblen (s (k + 1))
        omega
  have hpref_ext : ∀ s : ℕ → Bool, ∀ m1 m2 : ℕ, m1 ≤ m2 →
      ∃ r : List ℤ, pref s m2 = pref s m1 ++ r := by
    intro s m1 m2 hle
    induction hle with
    | refl => exact ⟨[], (List.append_nil _).symm⟩
    | @step m2 _ ih =>
        rcases ih with ⟨r, hr⟩
        exact ⟨r ++ block (s m2), by simp [pref, hr, List.append_assoc]⟩
  let seqE : (ℕ → Bool) → ℕ → ℤ := fun s k => (pref s (k + 1)).getD k 0
  have hseq_eq : ∀ s : ℕ → Bool, ∀ m k : ℕ, k < (pref s m).length →
      seqE s k = (pref s m).getD k 0 := by
    intro s m k hk
    rcases le_total (k + 1) m with hle | hle
    · rcases hpref_ext s (k + 1) m hle with ⟨r, hr⟩
      rw [hr]
      simp only [seqE, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (hpref_len s k)]
    · rcases hpref_ext s m (k + 1) hle with ⟨r, hr⟩
      simp only [seqE, hr, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
  have hpref_mem : ∀ s : ℕ → Bool, ∀ m : ℕ, ∀ d ∈ pref s m, d ∈ diffDigits n := by
    intro s m
    induction m with
    | zero => exact hP0
    | succ m ih =>
        intro d hd
        rcases List.mem_append.mp hd with h1 | h2
        · exact ih d h1
        · cases hs : s m <;> simp only [block, hs] at h2 <;> [exact hB d h2; exact hA d h2]
  have hseq_mem : ∀ s : ℕ → Bool, ∀ k : ℕ, seqE s k ∈ diffDigits n := by
    intro s k
    have hlt := hpref_len s k
    have hmem : (pref s (k + 1))[k] ∈ pref s (k + 1) := List.getElem_mem hlt
    have hgd : seqE s k = (pref s (k + 1))[k] := by
      simp [seqE, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [hgd]
    exact hpref_mem s (k + 1) _ hmem
  have hpref_fix : ∀ s : ℕ → Bool, ∀ m : ℕ,
      invBranchWord q (pref s m) 1 = invBranchWord q P0 1 := by
    intro s m
    induction m with
    | zero => rfl
    | succ m ih =>
        simp only [pref, invBranchWord_append, ih]
        cases s m <;> simp [block, hfixA, hfixB]
  have htele : ∀ u : List ℤ,
      (1 : ℂ) - (∑ k ∈ Finset.range u.length, (u.getD k 0 : ℂ) * q⁻¹ ^ (k + 1)) =
        q⁻¹ ^ u.length * invBranchWord q u 1 := by
    intro u
    induction u using List.reverseRecOn with
    | nil => simp [invBranchWord]
    | append_singleton p e ih =>
        rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
        have hsum_eq : (∑ k ∈ Finset.range p.length, ((p ++ [e]).getD k 0 : ℂ) * q⁻¹ ^ (k + 1)) =
            ∑ k ∈ Finset.range p.length, (p.getD k 0 : ℂ) * q⁻¹ ^ (k + 1) := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hlt : k < p.length := Finset.mem_range.mp hk
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        have hlast : (p ++ [e]).getD p.length 0 = e := by
          simp [List.getD_eq_getElem?_getD]
        rw [hsum_eq, hlast, ← sub_sub, ih, invBranchWord_append, pow_succ]
        simp only [invBranchWord_singleton]
        have hqinv : q⁻¹ ^ p.length * q⁻¹ * (q * invBranchWord q p 1) =
            q⁻¹ ^ p.length * invBranchWord q p 1 := by
          rw [mul_assoc (q⁻¹ ^ p.length), ← mul_assoc q⁻¹, inv_mul_cancel₀ hq0, one_mul]
        rw [mul_sub (q⁻¹ ^ p.length * q⁻¹), hqinv]
        ring
  have hseq_sum : ∀ s : ℕ → Bool,
      HasSum (fun k : ℕ => (seqE s k : ℂ) * q⁻¹ ^ (k + 1)) 1 := by
    intro s
    have hsm := (normDiffAttractor_summable hq hn1 (hseq_mem s)).hasSum
    suffices heq : (∑' k : ℕ, (seqE s k : ℂ) * q⁻¹ ^ (k + 1)) = 1 by rwa [← heq]
    by_contra hne
    set err : ℝ := ‖(1 : ℂ) - ∑' k : ℕ, (seqE s k : ℂ) * q⁻¹ ^ (k + 1)‖
    have herr : 0 < err := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have ht := Metric.tendsto_atTop.mp hsm.tendsto_sum_nat
    rcases ht (err / 2) (half_pos herr) with ⟨K1, hK1⟩
    set Bv : ℝ := max ‖invBranchWord q P0 1‖ 1
    have hBv : 0 < Bv := lt_of_lt_of_le one_pos (le_max_right _ _)
    rcases exists_pow_lt_of_lt_one (div_pos (half_pos herr) hBv) (inv_lt_one_of_one_lt₀ hq) with
      ⟨K2, hK2⟩
    let M : ℕ := max K1 K2 + 1
    let L : ℕ := (pref s M).length
    have hLM : max K1 K2 ≤ L := le_of_lt (hpref_len s (max K1 K2))
    have hsumL : (∑ k ∈ Finset.range L, (seqE s k : ℂ) * q⁻¹ ^ (k + 1)) =
        ∑ k ∈ Finset.range L, ((pref s M).getD k 0 : ℂ) * q⁻¹ ^ (k + 1) :=
      Finset.sum_congr rfl (fun k hk => by rw [hseq_eq s M k (Finset.mem_range.mp hk)])
    have hd1 : ‖(∑ k ∈ Finset.range L, (seqE s k : ℂ) * q⁻¹ ^ (k + 1)) -
        ∑' k : ℕ, (seqE s k : ℂ) * q⁻¹ ^ (k + 1)‖ < err / 2 := by
      simpa only [dist_eq_norm] using hK1 L ((le_max_left K1 K2).trans hLM)
    have hd2 : ‖(1 : ℂ) - ∑ k ∈ Finset.range L, (seqE s k : ℂ) * q⁻¹ ^ (k + 1)‖ < err / 2 := by
      rw [hsumL, htele (pref s M), hpref_fix s M, norm_mul, norm_pow, norm_inv]
      have hpow : ‖q‖⁻¹ ^ L ≤ ‖q‖⁻¹ ^ K2 :=
        pow_le_pow_of_le_one (inv_nonneg.mpr (by linarith only [hq]))
          (inv_le_one_of_one_le₀ hq.le) ((le_max_right K1 K2).trans hLM)
      calc ‖q‖⁻¹ ^ L * ‖invBranchWord q P0 1‖
          ≤ ‖q‖⁻¹ ^ K2 * Bv := mul_le_mul hpow (le_max_left _ _) (norm_nonneg _)
              (pow_nonneg (inv_nonneg.mpr (by linarith only [hq])) K2)
        _ < (err / 2 / Bv) * Bv := mul_lt_mul_of_pos_right hK2 hBv
        _ = err / 2 := div_mul_cancel₀ _ hBv.ne'
    have htri : err ≤ ‖(1 : ℂ) - ∑ k ∈ Finset.range L, (seqE s k : ℂ) * q⁻¹ ^ (k + 1)‖ +
        ‖(∑ k ∈ Finset.range L, (seqE s k : ℂ) * q⁻¹ ^ (k + 1)) -
          ∑' k : ℕ, (seqE s k : ℂ) * q⁻¹ ^ (k + 1)‖ := by
      simpa only [err, sub_add_sub_cancel] using
        norm_add_le ((1 : ℂ) - ∑ k ∈ Finset.range L, (seqE s k : ℂ) * q⁻¹ ^ (k + 1))
          ((∑ k ∈ Finset.range L, (seqE s k : ℂ) * q⁻¹ ^ (k + 1)) -
            ∑' k : ℕ, (seqE s k : ℂ) * q⁻¹ ^ (k + 1))
    linarith only [htri, hd1, hd2]
  let seqT : (ℕ → Bool) → ℕ → ℤ := fun s k => 2 * seqE s k
  have hinj : Function.Injective seqT := by
    intro s1 s2 h12
    by_contra hne
    have hex : ∃ m : ℕ, s1 m ≠ s2 m := Function.ne_iff.mp hne
    let m0 : ℕ := Nat.find hex
    have hm0 : s1 m0 ≠ s2 m0 := Nat.find_spec hex
    have hprev : pref s1 m0 = pref s2 m0 := by
      have : ∀ j : ℕ, j ≤ m0 → pref s1 j = pref s2 j := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ih =>
            intro hj
            have hlt : j < m0 := Nat.lt_of_succ_le hj
            have heqj : s1 j = s2 j := not_ne_iff.mp (Nat.find_min hex hlt)
            simp [pref, ih (Nat.le_of_lt hlt), heqj]
      exact this m0 le_rfl
    let k0 : ℕ := (pref s1 m0).length
    have heqk : seqE s1 k0 = seqE s2 k0 := by
      have := congrFun h12 k0
      simp only [seqT] at this
      omega
    have hval1 : seqE s1 k0 = (block (s1 m0)).headD 0 := by
      have hlt : k0 < (pref s1 (m0 + 1)).length := by
        simp only [pref, List.length_append, k0]
        have := hblen (s1 m0)
        omega
      rw [hseq_eq s1 (m0 + 1) k0 hlt]
      rcases hb : block (s1 m0) with _ | ⟨hd, tl⟩
      · have := hblen (s1 m0); simp [hb] at this
      · simp [pref, k0, hb, List.getD_eq_getElem?_getD]
    have hval2 : seqE s2 k0 = (block (s2 m0)).headD 0 := by
      have hlt : k0 < (pref s2 (m0 + 1)).length := by
        simp only [pref, List.length_append, ← hprev, k0]
        have := hblen (s2 m0)
        omega
      rw [hseq_eq s2 (m0 + 1) k0 hlt]
      rcases hb : block (s2 m0) with _ | ⟨hd, tl⟩
      · have := hblen (s2 m0); simp [hb] at this
      · simp [pref, ← hprev, k0, hb, List.getD_eq_getElem?_getD]
    rw [hval1, hval2] at heqk
    cases hs1 : s1 m0 <;> cases hs2 : s2 m0
    · exact hm0 (hs1.trans hs2.symm)
    · simp only [block, hs1, hs2, Bool.false_eq_true, ↓reduceIte] at heqk
      exact hdiff (by simpa [List.headD_eq_head?, List.getD_eq_getElem?_getD] using heqk.symm)
    · simp only [block, hs1, hs2, Bool.false_eq_true, ↓reduceIte] at heqk
      exact hdiff (by simpa [List.headD_eq_head?, List.getD_eq_getElem?_getD] using heqk)
    · exact hm0 (hs1.trans hs2.symm)
  have hmemS : ∀ s : ℕ → Bool, seqT s ∈ {t : ℕ → ℤ |
      (∀ k : ℕ, t k ∈ collinearDigits (2 * n - 1)) ∧
      HasSum (fun k : ℕ => (t k : ℂ) * q⁻¹ ^ k) (2 * q)} := by
    intro s
    refine ⟨fun k => (collinearDigits_two_n_sub_one hn1 _).mpr ⟨seqE s k, hseq_mem s k, rfl⟩, ?_⟩
    have h1 := (hseq_sum s).mul_left (2 * q)
    rw [mul_one] at h1
    refine h1.congr_fun (fun k => ?_)
    simp only [seqT, pow_succ']
    push_cast
    field_simp [hq0]
  intro hcnt
  have hsub : Set.range seqT ⊆ {t : ℕ → ℤ | (∀ k : ℕ, t k ∈ collinearDigits (2 * n - 1)) ∧
      HasSum (fun k : ℕ => (t k : ℂ) * q⁻¹ ^ k) (2 * q)} := by
    rintro _ ⟨s, rfl⟩
    exact hmemS s
  have huniv : (Set.univ : Set (ℕ → Bool)).Countable := by
    have hrng : (Set.range seqT).Countable := hcnt.mono hsub
    have hpre : (seqT ⁻¹' Set.range seqT).Countable :=
      hrng.preimage_of_injOn (fun _ _ _ _ h => hinj h)
    have heq : seqT ⁻¹' Set.range seqT = Set.univ :=
      Set.eq_univ_of_forall (fun s => ⟨s, rfl⟩)
    rwa [heq] at hpre
  rcases huniv.exists_eq_range Set.univ_nonempty with ⟨g, hg⟩
  let diag : ℕ → Bool := fun k => !(g k k)
  have hmem : diag ∈ Set.range g := by rw [← hg]; trivial
  rcases hmem with ⟨k, hk⟩
  have := congrFun hk k
  simp only [diag] at this
  cases g k k <;> simp at this

private theorem coord_diff_le {q c : ℂ} (hqy : q.im ≠ 0) (hδ : ‖c - q‖ ≤ |q.im| / 2) (w z : ℂ) :
    c.im ≠ 0 ∧
    |coordL1 c w - coordL1 q z| ≤
      ‖q‖ / |q.im| * ‖w - z‖ + 2 * (‖q‖ + |q.im|) / q.im ^ 2 * ‖w‖ * ‖c - q‖ ∧
    |coordL2 c w - coordL2 q z| ≤
      ‖q‖ ^ 2 / |q.im| * ‖w - z‖ +
        2 * ((2 * ‖q‖ + |q.im|) * |q.im| + ‖q‖ ^ 2) / q.im ^ 2 * ‖w‖ * ‖c - q‖ := by
  have hqyp : 0 < |q.im| := abs_pos.mpr hqy
  have him_diff : |c.im - q.im| ≤ ‖c - q‖ := by
    rw [← Complex.sub_im]
    exact Complex.abs_im_le_norm (c - q)
  have hcyp : |q.im| / 2 ≤ |c.im| := by
    have h1 : |q.im| - |c.im| ≤ |c.im - q.im| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub q.im c.im
    linarith only [h1, him_diff, hδ]
  have hcy : c.im ≠ 0 := abs_pos.mp (lt_of_lt_of_le (half_pos hqyp) hcyp)
  have hpair : ∀ a b : ℂ, |(a * w).im / c.im - (b * z).im / q.im| ≤
      ‖b‖ / |q.im| * ‖w - z‖ +
        2 * (‖a - b‖ * |q.im| + ‖b‖ * ‖c - q‖) / q.im ^ 2 * ‖w‖ := by
    intro a b
    have hsplit : (a * w).im / c.im - (b * z).im / q.im =
        (b * (w - z)).im / q.im +
          (((a - b) * w).im * q.im + (b * w).im * (q.im - c.im)) / (c.im * q.im) := by
      have h1 : (b * (w - z)).im = (b * w).im - (b * z).im := by rw [mul_sub, Complex.sub_im]
      have h2 : ((a - b) * w).im = (a * w).im - (b * w).im := by rw [sub_mul, Complex.sub_im]
      rw [h1, h2]
      field_simp [hcy, hqy]
      ring
    have hden : q.im ^ 2 / 2 ≤ |c.im * q.im| := by
      rw [abs_mul, ← sq_abs, sq]
      calc |q.im| * |q.im| / 2 = (|q.im| / 2) * |q.im| := by ring
        _ ≤ |c.im| * |q.im| := mul_le_mul_of_nonneg_right hcyp hqyp.le
    have ht1 : |(b * (w - z)).im / q.im| ≤ ‖b‖ / |q.im| * ‖w - z‖ := by
      rw [abs_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans (norm_mul_le _ _)) hqyp.le
    have ht2 : |(((a - b) * w).im * q.im + (b * w).im * (q.im - c.im)) / (c.im * q.im)| ≤
        2 * (‖a - b‖ * |q.im| + ‖b‖ * ‖c - q‖) / q.im ^ 2 * ‖w‖ := by
      rw [abs_div]
      have hn1 : |((a - b) * w).im * q.im| ≤ ‖a - b‖ * ‖w‖ * |q.im| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((Complex.abs_im_le_norm _).trans (norm_mul_le _ _)) hqyp.le
      have hn2 : |(b * w).im * (q.im - c.im)| ≤ ‖b‖ * ‖w‖ * ‖c - q‖ := by
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul ((Complex.abs_im_le_norm _).trans (norm_mul_le _ _)) him_diff
          (abs_nonneg _) (by positivity)
      have hnum : |((a - b) * w).im * q.im + (b * w).im * (q.im - c.im)| ≤
          (‖a - b‖ * |q.im| + ‖b‖ * ‖c - q‖) * ‖w‖ := by
        have htri := abs_add_le (((a - b) * w).im * q.im) ((b * w).im * (q.im - c.im))
        linarith only [htri, hn1, hn2,
          (show ‖a - b‖ * ‖w‖ * |q.im| + ‖b‖ * ‖w‖ * ‖c - q‖ =
            (‖a - b‖ * |q.im| + ‖b‖ * ‖c - q‖) * ‖w‖ by ring)]
      calc |((a - b) * w).im * q.im + (b * w).im * (q.im - c.im)| / |c.im * q.im|
          ≤ ((‖a - b‖ * |q.im| + ‖b‖ * ‖c - q‖) * ‖w‖) / (q.im ^ 2 / 2) :=
            div_le_div₀ (by positivity) hnum (half_pos (sq_pos_of_ne_zero hqy)) hden
        _ = 2 * (‖a - b‖ * |q.im| + ‖b‖ * ‖c - q‖) / q.im ^ 2 * ‖w‖ := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  refine ⟨hcy, ?_, ?_⟩
  · simpa only [coordL1,
      (show 2 * (‖c - q‖ * |q.im| + ‖q‖ * ‖c - q‖) / q.im ^ 2 * ‖w‖ =
        2 * (‖q‖ + |q.im|) / q.im ^ 2 * ‖w‖ * ‖c - q‖ by ring)] using hpair c q
  · have hcsq : ‖c ^ 2 - q ^ 2‖ ≤ (2 * ‖q‖ + |q.im|) * ‖c - q‖ := by
      have hfac : c ^ 2 - q ^ 2 = (c + q) * (c - q) := by ring
      have hcq : ‖c + q‖ ≤ 2 * ‖q‖ + |q.im| := by
        have h1 : ‖c + q‖ ≤ ‖(2 : ℂ) * q‖ + ‖c - q‖ := by
          rw [show c + q = (2 : ℂ) * q + (c - q) by ring]
          exact norm_add_le _ _
        rw [norm_mul, Complex.norm_ofNat] at h1
        linarith only [h1, hδ, hqyp]
      rw [hfac, norm_mul]
      exact mul_le_mul_of_nonneg_right hcq (norm_nonneg _)
    have hp2 := hpair (c ^ 2) (q ^ 2)
    rw [norm_pow] at hp2
    have hstep : 2 * (‖c ^ 2 - q ^ 2‖ * |q.im| + ‖q‖ ^ 2 * ‖c - q‖) / q.im ^ 2 * ‖w‖ ≤
        2 * ((2 * ‖q‖ + |q.im|) * |q.im| + ‖q‖ ^ 2) / q.im ^ 2 * ‖w‖ * ‖c - q‖ := by
      have h1 : ‖c ^ 2 - q ^ 2‖ * |q.im| + ‖q‖ ^ 2 * ‖c - q‖ ≤
          ((2 * ‖q‖ + |q.im|) * |q.im| + ‖q‖ ^ 2) * ‖c - q‖ := by
        have hm := mul_le_mul_of_nonneg_right hcsq hqyp.le
        linarith only [hm,
          (show (2 * ‖q‖ + |q.im|) * ‖c - q‖ * |q.im| + ‖q‖ ^ 2 * ‖c - q‖ =
            ((2 * ‖q‖ + |q.im|) * |q.im| + ‖q‖ ^ 2) * ‖c - q‖ by ring)]
      calc 2 * (‖c ^ 2 - q ^ 2‖ * |q.im| + ‖q‖ ^ 2 * ‖c - q‖) / q.im ^ 2 * ‖w‖
          ≤ 2 * (((2 * ‖q‖ + |q.im|) * |q.im| + ‖q‖ ^ 2) * ‖c - q‖) / q.im ^ 2 * ‖w‖ := by
            gcongr
        _ = 2 * ((2 * ‖q‖ + |q.im|) * |q.im| + ‖q‖ ^ 2) / q.im ^ 2 * ‖w‖ * ‖c - q‖ := by ring
    simp only [coordL2]
    exact hp2.trans (add_le_add_right hstep _)

private theorem trapV_diff_le {n : ℕ} (hn : 2 ≤ n) {q c : ℂ} (hq : 1 < ‖q‖)
    (hδ : ‖c - q‖ ≤ 1 / 4) :
    |((n : ℝ) - 1 / 2 - |c.re|) / ‖c‖ ^ 2 - ((n : ℝ) - 1 / 2 - |q.re|) / ‖q‖ ^ 2| ≤
      8 * (n : ℝ) * ‖q‖ * ‖c - q‖ := by
  have hc_lo : 3 / 4 ≤ ‖c‖ := by
    have h1 : ‖q‖ - ‖c‖ ≤ ‖c - q‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le q c
    linarith only [hq, h1, hδ]
  have hc_hi : ‖c‖ ≤ 2 * ‖q‖ := by
    have h1 : ‖c‖ ≤ ‖q‖ + ‖c - q‖ := by
      simpa only [add_sub_cancel] using norm_add_le q (c - q)
    linarith only [h1, hδ, hq]
  have hre : |(|c.re| - |q.re|)| ≤ ‖c - q‖ :=
    (abs_abs_sub_abs_le_abs_sub c.re q.re).trans
      (by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm (c - q))
  have hnsq : |‖q‖ ^ 2 - ‖c‖ ^ 2| ≤ 3 * ‖q‖ * ‖c - q‖ := by
    have hfac : |‖q‖ ^ 2 - ‖c‖ ^ 2| = (‖q‖ + ‖c‖) * |‖q‖ - ‖c‖| := by
      have : ‖q‖ ^ 2 - ‖c‖ ^ 2 = (‖q‖ + ‖c‖) * (‖q‖ - ‖c‖) := by ring
      rw [this, abs_mul, abs_of_pos (by linarith only [hq, hc_lo])]
    rw [hfac]
    refine mul_le_mul (by linarith only [hc_hi]) ?_ (abs_nonneg _) (by linarith only [hq])
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le c q
  have hq2 : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (by linarith only [hq])
  have hc2 : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (by linarith only [hc_lo])
  have heq : ((n : ℝ) - 1 / 2 - |c.re|) / ‖c‖ ^ 2 - ((n : ℝ) - 1 / 2 - |q.re|) / ‖q‖ ^ 2 =
      ((|q.re| - |c.re|) * ‖q‖ ^ 2 + ((n : ℝ) - 1 / 2 - |q.re|) * (‖q‖ ^ 2 - ‖c‖ ^ 2)) /
        (‖c‖ ^ 2 * ‖q‖ ^ 2) := by
    field_simp [hq2.ne', hc2.ne']
    ring
  rw [heq, abs_div, abs_of_pos (mul_pos hc2 hq2)]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmid : |((n : ℝ) - 1 / 2 - |q.re|)| ≤ (n : ℝ) * ‖q‖ := by
    have hqr : |q.re| ≤ ‖q‖ := Complex.abs_re_le_norm q
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · nlinarith only [hqr, hn2, hq]
    · have : 0 ≤ |q.re| := abs_nonneg _
      nlinarith only [this, hn2, hq]
  have hnum : |(|q.re| - |c.re|) * ‖q‖ ^ 2 +
        ((n : ℝ) - 1 / 2 - |q.re|) * (‖q‖ ^ 2 - ‖c‖ ^ 2)| ≤
      4 * (n : ℝ) * ‖q‖ ^ 2 * ‖c - q‖ := by
    have ht1 : |(|q.re| - |c.re|) * ‖q‖ ^ 2| ≤ ‖q‖ ^ 2 * ‖c - q‖ := by
      rw [abs_mul, abs_sub_comm, abs_of_pos hq2, mul_comm]
      exact mul_le_mul_of_nonneg_left hre hq2.le
    have ht2 : |((n : ℝ) - 1 / 2 - |q.re|) * (‖q‖ ^ 2 - ‖c‖ ^ 2)| ≤
        3 * (n : ℝ) * ‖q‖ ^ 2 * ‖c - q‖ := by
      rw [abs_mul]
      calc |((n : ℝ) - 1 / 2 - |q.re|)| * |‖q‖ ^ 2 - ‖c‖ ^ 2|
          ≤ ((n : ℝ) * ‖q‖) * (3 * ‖q‖ * ‖c - q‖) :=
            mul_le_mul hmid hnsq (abs_nonneg _) (by positivity)
        _ = 3 * (n : ℝ) * ‖q‖ ^ 2 * ‖c - q‖ := by ring
    have htri := abs_add_le ((|q.re| - |c.re|) * ‖q‖ ^ 2)
      (((n : ℝ) - 1 / 2 - |q.re|) * (‖q‖ ^ 2 - ‖c‖ ^ 2))
    have h1n : ‖q‖ ^ 2 * ‖c - q‖ ≤ (n : ℝ) * ‖q‖ ^ 2 * ‖c - q‖ := by
      rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) (by linarith only [hn2])
    linarith only [htri, ht1, ht2, h1n]
  have hden : (1 / 2 : ℝ) * ‖q‖ ^ 2 ≤ ‖c‖ ^ 2 * ‖q‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hc_lo]) hq2.le
  calc |(|q.re| - |c.re|) * ‖q‖ ^ 2 + ((n : ℝ) - 1 / 2 - |q.re|) * (‖q‖ ^ 2 - ‖c‖ ^ 2)| /
        (‖c‖ ^ 2 * ‖q‖ ^ 2)
      ≤ (4 * (n : ℝ) * ‖q‖ ^ 2 * ‖c - q‖) / ((1 / 2 : ℝ) * ‖q‖ ^ 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 8 * (n : ℝ) * ‖c - q‖ := by field_simp [hq2.ne']; ring
    _ ≤ 8 * (n : ℝ) * ‖q‖ * ‖c - q‖ := by
        have h1 : 8 * (n : ℝ) ≤ 8 * (n : ℝ) * ‖q‖ :=
          le_mul_of_one_le_right (by positivity) hq.le
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

private theorem escape_region_invariant {n : ℕ} {c : ℂ} (him : c.im ≠ 0) {L1 : ℝ}
    (hL1 : (n : ℝ) - 1 / 2 ≤ L1)
    (hinv : L1 + ((n : ℝ) - 1) ≤ (‖c‖ ^ 2 - 2 * |c.re|) * L1)
    {w : ℂ} (hw : L1 ≤ |coordL1 c w| ∨ L1 + ((n : ℝ) - 1) ≤ |coordL2 c w|)
    {e : ℤ} (he : e ∈ diffDigits n) :
    L1 ≤ |coordL1 c (c * w - (e : ℂ))| ∨
      L1 + ((n : ℝ) - 1) ≤ |coordL2 c (c * w - (e : ℂ))| := by
  rcases coord_step him w (e : ℝ) with ⟨hs1, hs2⟩
  rw [Complex.ofReal_intCast] at hs1 hs2
  have he_le : |(e : ℝ)| ≤ (n : ℝ) - 1 := by
    rw [← Int.cast_abs]
    change |e| ≤ (n : ℤ) - 1 at he
    exact_mod_cast he
  rcases hw with h1 | h2
  · by_cases h1' : L1 ≤ |coordL1 c (c * w - (e : ℂ))|
    · exact Or.inl h1'
    · right
      rw [not_le] at h1'
      rw [hs2]
      have htri : ‖c‖ ^ 2 * |coordL1 c w| - 2 * |c.re| * |coordL1 c (c * w - (e : ℂ))| ≤
          |2 * c.re * coordL1 c (c * w - (e : ℂ)) - ‖c‖ ^ 2 * coordL1 c w| := by
        have h := abs_sub_abs_le_abs_sub (‖c‖ ^ 2 * coordL1 c w)
          (2 * c.re * coordL1 c (c * w - (e : ℂ)))
        rw [abs_sub_comm] at h
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖c‖), abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
        exact h
      have hm1 : ‖c‖ ^ 2 * L1 ≤ ‖c‖ ^ 2 * |coordL1 c w| :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖c‖)
      have hm2 : 2 * |c.re| * |coordL1 c (c * w - (e : ℂ))| ≤ 2 * |c.re| * L1 :=
        mul_le_mul_of_nonneg_left h1'.le (by positivity)
      have _ := hL1
      linarith only [htri, hm1, hm2, hinv]
  · left
    rw [hs1]
    have h := abs_sub_abs_le_abs_sub (coordL2 c w) (e : ℝ)
    linarith only [h, h2, he_le]

private theorem capture_depth_lower_of_gap {n : ℕ} (hn : 2 ≤ n) {q c : ℂ}
    (hqlens : q ∈ canonicalLens n) (hqy : q.im ≠ 0) {gap L1 : ℝ}
    (hL1 : (n : ℝ) - 1 / 2 ≤ L1)
    (hsep : ∀ u : List ℤ, (∀ d ∈ u, d ∈ diffDigits n) →
      gap < max (|coordL1 q (invBranchWord q u 1)| - ((n : ℝ) - 1 / 2 - |q.re|) / ‖q‖ ^ 2)
        (|coordL2 q (invBranchWord q u 1)| - ((n : ℝ) - 1 / 2)))
    (hδy : ‖c - q‖ ≤ |q.im| / 2) (hδ4 : ‖c - q‖ ≤ 1 / 4)
    (hclens : c ∈ canonicalLens n)
    (hcinv : L1 + ((n : ℝ) - 1) ≤ (‖c‖ ^ 2 - 2 * |c.re|) * L1)
    {Bw : ℝ} (hBw_pos : 0 < Bw)
    (hBw : ∀ w : ℂ, |coordL1 c w| < L1 → |coordL2 c w| < L1 + ((n : ℝ) - 1) → ‖w‖ ≤ Bw)
    (herr_small :
      2 * ((2 * ‖q‖ + |q.im|) * |q.im| + ‖q‖ ^ 2) / q.im ^ 2 * Bw * ‖c - q‖ +
        8 * (n : ℝ) * ‖q‖ * ‖c - q‖ ≤ gap / 2)
    {u : List ℤ} (hu : ∀ d ∈ u, d ∈ diffDigits n)
    (hcap : invBranchWord c u 1 ∈ canonicalTrap n c) :
    (gap / 2) * (|q.im| / ‖q‖ ^ 2) * ((‖q‖ - 1) / Bw) * ‖q‖⁻¹ ^ u.length ≤ ‖c - q‖ := by
  have hq1 : 1 < ‖q‖ := hqlens.1
  have hc1 : 1 < ‖c‖ := hclens.1
  have hqyp : 0 < |q.im| := abs_pos.mpr hqy
  rcases coord_diff_le hqy hδy 0 0 with ⟨hcy, _, _⟩
  have hno_esc : ∀ p s : List ℤ, p ++ s = u →
      |coordL1 c (invBranchWord c p 1)| < L1 ∧
      |coordL2 c (invBranchWord c p 1)| < L1 + ((n : ℝ) - 1) := by
    intro p s hps
    by_contra hesc
    have hor : L1 ≤ |coordL1 c (invBranchWord c p 1)| ∨
        L1 + ((n : ℝ) - 1) ≤ |coordL2 c (invBranchWord c p 1)| := by
      by_cases h1 : |coordL1 c (invBranchWord c p 1)| < L1
      · right; exact not_lt.mp (fun h2 => hesc ⟨h1, h2⟩)
      · left; exact not_lt.mp h1
    have hprop : ∀ r : List ℤ, (∀ d ∈ r, d ∈ diffDigits n) →
        ∀ w : ℂ, (L1 ≤ |coordL1 c w| ∨ L1 + ((n : ℝ) - 1) ≤ |coordL2 c w|) →
          L1 ≤ |coordL1 c (invBranchWord c r w)| ∨
            L1 + ((n : ℝ) - 1) ≤ |coordL2 c (invBranchWord c r w)| := by
      intro r hr w hw
      induction r generalizing w with
      | nil => exact hw
      | cons d ds ih =>
          exact ih (fun x hx => hr x (List.mem_cons_of_mem d hx)) _
            (escape_region_invariant hcy hL1 hcinv hw (hr d List.mem_cons_self))
    have hend := hprop s (fun d hd => hu d (hps ▸ List.mem_append_right p hd)) _ hor
    rw [← invBranchWord_append, hps] at hend
    rcases hend with h1 | h2
    · have hVc : ((n : ℝ) - 1 / 2 - |c.re|) / ‖c‖ ^ 2 < L1 := by
        have hc2 : 1 < ‖c‖ ^ 2 := one_lt_pow₀ hc1 (by norm_num)
        have hpos : 0 < (n : ℝ) - 1 / 2 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith only [this]
        have hlt : (n : ℝ) - 1 / 2 - |c.re| < L1 * ‖c‖ ^ 2 := by
          have : L1 < L1 * ‖c‖ ^ 2 := lt_mul_of_one_lt_right (lt_of_lt_of_le hpos hL1) hc2
          have : 0 ≤ |c.re| := abs_nonneg _
          linarith only [hL1, ‹L1 < L1 * ‖c‖ ^ 2›, ‹0 ≤ |c.re|›]
        exact (div_lt_iff₀ (by linarith only [hc2])).mpr hlt
      linarith only [h1, hcap.2, hVc]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      linarith only [h2, hcap.1, hL1, hn1]
  have hdrift' : ∀ p : List ℤ, (∃ s : List ℤ, p ++ s = u) →
      ‖invBranchWord c p 1 - invBranchWord q p 1‖ ≤
        Bw / (‖q‖ - 1) * (‖q‖ ^ p.length - 1) * ‖c - q‖ := by
    intro p
    induction p using List.reverseRecOn with
    | nil => intro _; simp [invBranchWord]
    | append_singleton p e ih =>
        rintro ⟨s, hps⟩
        have hprev := ih ⟨e :: s, by simpa [List.append_assoc] using hps⟩
        rcases hno_esc p (e :: s) (by simpa [List.append_assoc] using hps) with ⟨hl1, hl2⟩
        have hwp : ‖invBranchWord c p 1‖ ≤ Bw := hBw _ hl1 hl2
        have hrec : invBranchWord c (p ++ [e]) 1 - invBranchWord q (p ++ [e]) 1 =
            q * (invBranchWord c p 1 - invBranchWord q p 1) +
              (c - q) * invBranchWord c p 1 := by
          rw [invBranchWord_append, invBranchWord_append]
          simp only [invBranchWord_singleton]
          ring
        rw [hrec, List.length_append, List.length_singleton, pow_succ']
        have h1 : ‖q * (invBranchWord c p 1 - invBranchWord q p 1) +
              (c - q) * invBranchWord c p 1‖ ≤
            ‖q‖ * (Bw / (‖q‖ - 1) * (‖q‖ ^ p.length - 1) * ‖c - q‖) + Bw * ‖c - q‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
          refine add_le_add (mul_le_mul_of_nonneg_left hprev (norm_nonneg q)) ?_
          rw [mul_comm ‖c - q‖]
          exact mul_le_mul_of_nonneg_right hwp (norm_nonneg _)
        have hq1p : (‖q‖ - 1) ≠ 0 := (sub_pos.mpr hq1).ne'
        have hid : ‖q‖ * (Bw / (‖q‖ - 1) * (‖q‖ ^ p.length - 1) * ‖c - q‖) + Bw * ‖c - q‖ =
            Bw / (‖q‖ - 1) * (‖q‖ * ‖q‖ ^ p.length - 1) * ‖c - q‖ := by
          field_simp [hq1p]
          ring
        rwa [hid] at h1
  have hdu : ‖invBranchWord c u 1 - invBranchWord q u 1‖ ≤
      Bw / (‖q‖ - 1) * ‖q‖ ^ u.length * ‖c - q‖ := by
    refine (hdrift' u ⟨[], List.append_nil u⟩).trans ?_
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only : ‖q‖ ^ u.length - 1 ≤ ‖q‖ ^ u.length)
        (div_nonneg hBw_pos.le (sub_pos.mpr hq1).le)) (norm_nonneg _)
  rcases hno_esc u [] (List.append_nil u) with ⟨hul1, hul2⟩
  have hwu : ‖invBranchWord c u 1‖ ≤ Bw := hBw _ hul1 hul2
  rcases coord_diff_le hqy hδy (invBranchWord c u 1) (invBranchWord q u 1) with ⟨_, hcd1, hcd2⟩
  have hVd := trapV_diff_le hn hq1 hδ4
  have hgap2 : gap / 2 ≤ ‖q‖ ^ 2 / |q.im| * ‖invBranchWord c u 1 - invBranchWord q u 1‖ := by
    rcases lt_max_iff.mp (hsep u hu) with hs1 | hs2
    · have htri : |coordL1 q (invBranchWord q u 1)| - |coordL1 c (invBranchWord c u 1)| ≤
          |coordL1 c (invBranchWord c u 1) - coordL1 q (invBranchWord q u 1)| := by
        rw [abs_sub_comm]
        exact abs_sub_abs_le_abs_sub _ _
      have hvtri : ((n : ℝ) - 1 / 2 - |c.re|) / ‖c‖ ^ 2 -
            ((n : ℝ) - 1 / 2 - |q.re|) / ‖q‖ ^ 2 ≤
          |((n : ℝ) - 1 / 2 - |c.re|) / ‖c‖ ^ 2 - ((n : ℝ) - 1 / 2 - |q.re|) / ‖q‖ ^ 2| :=
        le_abs_self _
      have hc1le : 2 * (‖q‖ + |q.im|) / q.im ^ 2 * ‖invBranchWord c u 1‖ * ‖c - q‖ ≤
          2 * ((2 * ‖q‖ + |q.im|) * |q.im| + ‖q‖ ^ 2) / q.im ^ 2 * Bw * ‖c - q‖ := by
        have hk : (‖q‖ + |q.im|) ≤ (2 * ‖q‖ + |q.im|) * |q.im| + ‖q‖ ^ 2 := by
          nlinarith only [hq1, hqyp, Complex.abs_im_le_norm q]
        have hq2p : 0 ≤ 2 / q.im ^ 2 := by positivity
        have hd0 : 0 ≤ ‖c - q‖ := norm_nonneg _
        have h1 : (‖q‖ + |q.im|) * ‖invBranchWord c u 1‖ ≤
            ((2 * ‖q‖ + |q.im|) * |q.im| + ‖q‖ ^ 2) * Bw :=
          mul_le_mul hk hwu (norm_nonneg _) (by positivity)
        calc 2 * (‖q‖ + |q.im|) / q.im ^ 2 * ‖invBranchWord c u 1‖ * ‖c - q‖
            = (2 / q.im ^ 2) * ((‖q‖ + |q.im|) * ‖invBranchWord c u 1‖) * ‖c - q‖ := by ring
          _ ≤ (2 / q.im ^ 2) * (((2 * ‖q‖ + |q.im|) * |q.im| + ‖q‖ ^ 2) * Bw) * ‖c - q‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hq2p) hd0
          _ = 2 * ((2 * ‖q‖ + |q.im|) * |q.im| + ‖q‖ ^ 2) / q.im ^ 2 * Bw * ‖c - q‖ := by ring
      have hqle : ‖q‖ / |q.im| * ‖invBranchWord c u 1 - invBranchWord q u 1‖ ≤
          ‖q‖ ^ 2 / |q.im| * ‖invBranchWord c u 1 - invBranchWord q u 1‖ :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by nlinarith only [hq1]) hqyp.le) (norm_nonneg _)
      linarith only [hs1, hcap.2, htri, hvtri, hVd, hcd1, hc1le, herr_small, hqle]
    · have htri : |coordL2 q (invBranchWord q u 1)| - |coordL2 c (invBranchWord c u 1)| ≤
          |coordL2 c (invBranchWord c u 1) - coordL2 q (invBranchWord q u 1)| := by
        rw [abs_sub_comm]
        exact abs_sub_abs_le_abs_sub _ _
      have hc2le : 2 * ((2 * ‖q‖ + |q.im|) * |q.im| + ‖q‖ ^ 2) / q.im ^ 2 *
            ‖invBranchWord c u 1‖ * ‖c - q‖ ≤
          2 * ((2 * ‖q‖ + |q.im|) * |q.im| + ‖q‖ ^ 2) / q.im ^ 2 * Bw * ‖c - q‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwu (by positivity)) (norm_nonneg _)
      have hvd0 : 0 ≤ 8 * (n : ℝ) * ‖q‖ * ‖c - q‖ := by positivity
      linarith only [hs2, hcap.1, htri, hcd2, hc2le, hvd0, herr_small]
  have hcomb : gap / 2 ≤
      (‖q‖ ^ 2 / |q.im|) * (Bw / (‖q‖ - 1)) * ‖q‖ ^ u.length * ‖c - q‖ := by
    calc gap / 2 ≤ ‖q‖ ^ 2 / |q.im| * (Bw / (‖q‖ - 1) * ‖q‖ ^ u.length * ‖c - q‖) :=
          hgap2.trans (mul_le_mul_of_nonneg_left hdu (by positivity))
      _ = (‖q‖ ^ 2 / |q.im|) * (Bw / (‖q‖ - 1)) * ‖q‖ ^ u.length * ‖c - q‖ := by ring
  have hq0 : ‖q‖ ≠ 0 := by linarith only [hq1]
  have hq10 : ‖q‖ - 1 ≠ 0 := (sub_pos.mpr hq1).ne'
  have hpos : 0 < (|q.im| / ‖q‖ ^ 2) * ((‖q‖ - 1) / Bw) * ‖q‖⁻¹ ^ u.length := by positivity
  have hm := mul_le_mul_of_nonneg_left hcomb hpos.le
  have hrhs : ((|q.im| / ‖q‖ ^ 2) * ((‖q‖ - 1) / Bw) * ‖q‖⁻¹ ^ u.length) *
      ((‖q‖ ^ 2 / |q.im|) * (Bw / (‖q‖ - 1)) * ‖q‖ ^ u.length * ‖c - q‖) = ‖c - q‖ := by
    have hqp : 0 < ‖q‖ := by linarith only [hq1]
    rw [inv_pow]
    field_simp [hq0, hqyp.ne', hq10, hBw_pos.ne', (pow_pos hqp u.length).ne']
  rw [hrhs] at hm
  linarith only [hm,
    (show ((|q.im| / ‖q‖ ^ 2) * ((‖q‖ - 1) / Bw) * ‖q‖⁻¹ ^ u.length) * (gap / 2) =
      (gap / 2) * (|q.im| / ‖q‖ ^ 2) * ((‖q‖ - 1) / Bw) * ‖q‖⁻¹ ^ u.length by ring)]

private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt two_pos]
  have hm := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  have hi : (1 / 2 : ℝ) < (Real.exp (1 / 2))⁻¹ := by rw [← Real.exp_neg]; linarith only [hm]
  have hmul := mul_lt_mul_of_pos_right hi (Real.exp_pos (1 / 2))
  rw [inv_mul_cancel₀ (Real.exp_pos (1 / 2)).ne'] at hmul
  linarith only [hmul]

private theorem log_inv_sqrt_bounds {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    Real.log (1 / x) * Real.sqrt x ≤ 2 ∧ (Real.log (1 / x)) ^ 2 * Real.sqrt x ≤ 4 := by
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1x : 0 < 1 / x := one_div_pos.mpr hx
  have hnn : 0 ≤ Real.log (1 / x) := Real.log_nonneg ((one_le_div hx).mpr hx1)
  refine ⟨?_, ?_⟩
  · have hr : 0 < Real.sqrt (1 / x) := Real.sqrt_pos.mpr h1x
    have h1 : Real.log (Real.sqrt (1 / x)) ≤ Real.sqrt (1 / x) :=
      (Real.log_le_sub_one_of_pos hr).trans (by linarith only)
    have h2 : Real.log (1 / x) = 2 * Real.log (Real.sqrt (1 / x)) := by
      rw [← Real.sq_sqrt h1x.le, Real.log_pow]; norm_num
    calc Real.log (1 / x) * Real.sqrt x
        ≤ 2 * Real.sqrt (1 / x) * Real.sqrt x :=
          mul_le_mul_of_nonneg_right (by linarith only [h1, h2]) hs0.le
      _ = 2 := by rw [one_div, Real.sqrt_inv, mul_assoc, inv_mul_cancel₀ hs0.ne', mul_one]
  · set u : ℝ := Real.sqrt (Real.sqrt (1 / x))
    have hu : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h1x)
    have hu2 : u ^ 2 = Real.sqrt (1 / x) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hu4 : u ^ 4 = 1 / x := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hu2, Real.sq_sqrt h1x.le]
    have hl2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp two_pos).mpr
      (by linarith only [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
    have hlu : Real.log u ≤ u / 2 := by
      have h1 := Real.log_le_sub_one_of_pos (half_pos hu)
      rw [Real.log_div hu.ne' two_ne_zero] at h1; linarith only [h1, hl2]
    have hl4 : Real.log (1 / x) ≤ 2 * u := by
      have h1 : Real.log (1 / x) = 4 * Real.log u := by rw [← hu4, Real.log_pow]; norm_num
      linarith only [h1, hlu]
    calc (Real.log (1 / x)) ^ 2 * Real.sqrt x
        ≤ (2 * u) ^ 2 * Real.sqrt x :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hl4 2) hs0.le
      _ = 4 * (u ^ 2 * Real.sqrt x) := by ring
      _ = 4 := by rw [hu2, one_div, Real.sqrt_inv, inv_mul_cancel₀ hs0.ne', mul_one]

private theorem log_inv_sq_tiny {x : ℝ} (hx : 0 < x) (hδ : x < (10 : ℝ)⁻¹ ^ 9) :
    (3 * Real.log (1 / x) + 5) ^ 2 * x < 1 / 1000 := by
  set u : ℝ := Real.exp (Real.log (1 / x) / 6)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu6 : u ^ 6 = 1 / x := by
    simp only [u, ← Real.exp_nat_mul]
    rw [show (6 : ℕ) * (Real.log (1 / x) / 6) = Real.log (1 / x) by ring,
      Real.exp_log (one_div_pos.mpr hx)]
  have hu31 : (31 : ℝ) < u := by
    have h1 : (31 : ℝ) ^ 6 < u ^ 6 := by
      rw [hu6, lt_div_iff₀ hx]
      linarith only [mul_lt_mul_of_pos_left hδ (by norm_num : (0 : ℝ) < (31 : ℝ) ^ 6)]
    exact lt_of_pow_lt_pow_left₀ 6 hu_pos.le h1
  have hlog6 : Real.log (1 / x) ≤ 6 * u := by
    have h1 : Real.log (1 / x) / 6 ≤ u := by
      linarith only [Real.add_one_le_exp (Real.log (1 / x) / 6)]
    linarith only [h1]
  have hnn : 0 ≤ 3 * Real.log (1 / x) + 5 := by
    have := Real.log_nonneg ((one_le_div hx).mpr (show x ≤ 1 by linarith only [hδ]))
    linarith only [this]
  have hle19 : 3 * Real.log (1 / x) + 5 ≤ 19 * u := by linarith only [hlog6, hu31]
  have hcube : ((3 * Real.log (1 / x) + 5) ^ 2 * x) ^ 3 < (1 / 1000 : ℝ) ^ 3 := by
    have h1 : (3 * Real.log (1 / x) + 5) ^ 6 ≤ (19 : ℝ) ^ 6 * u ^ 6 := by
      simpa only [mul_pow] using pow_le_pow_left₀ hnn hle19 6
    have hx2 : x ^ 2 < ((10 : ℝ)⁻¹ ^ 9) ^ 2 := pow_lt_pow_left₀ hδ hx.le (by norm_num)
    calc ((3 * Real.log (1 / x) + 5) ^ 2 * x) ^ 3
        = (3 * Real.log (1 / x) + 5) ^ 6 * x ^ 3 := by ring
      _ ≤ (19 : ℝ) ^ 6 * (u ^ 6 * x) * x ^ 2 := by
          have := mul_le_mul_of_nonneg_right h1 (pow_nonneg hx.le 3); linarith only [this]
      _ = (19 : ℝ) ^ 6 * x ^ 2 := by rw [hu6, one_div_mul_cancel hx.ne', mul_one]
      _ < (19 : ℝ) ^ 6 * ((10 : ℝ)⁻¹ ^ 9) ^ 2 := mul_lt_mul_of_pos_left hx2 (by norm_num)
      _ < (1 / 1000 : ℝ) ^ 3 := by norm_num
  exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hcube

private theorem scale_annulus_ceil {q α0 c : ℂ} (hq1 : 1 < ‖q‖) {R1 R2 : ℝ}
    (hR1 : 0 < R1) (hR2 : ‖q‖ * R1 ≤ R2) (hαp : 0 < ‖α0‖) (hδ0 : 0 < ‖c - q‖)
    (M0 K0 : ℕ) (hsmall : ‖q‖ ^ (M0 + K0) * (‖α0‖ * ‖c - q‖) < R1) :
    ∃ m L : ℕ, m = L + K0 ∧ M0 ≤ L ∧
      R1 ≤ ‖q ^ m * α0 * (c - q)‖ ∧ ‖q ^ m * α0 * (c - q)‖ ≤ R2 ∧
      Real.log (R1 / (‖α0‖ * ‖c - q‖)) / Real.log ‖q‖ ≤ (m : ℝ) ∧
      (m : ℝ) < Real.log (R1 / (‖α0‖ * ‖c - q‖)) / Real.log ‖q‖ + 1 := by
  have hqpos : 0 < ‖q‖ := zero_lt_one.trans hq1
  have hlogq : 0 < Real.log ‖q‖ := Real.log_pos hq1
  have had : 0 < ‖α0‖ * ‖c - q‖ := mul_pos hαp hδ0
  set t_raw : ℝ := Real.log (R1 / (‖α0‖ * ‖c - q‖)) / Real.log ‖q‖
  have hraw : ((M0 + K0 : ℕ) : ℝ) < t_raw := by
    rw [lt_div_iff₀ hlogq, ← Real.log_pow]
    exact Real.log_lt_log (pow_pos hqpos _) ((lt_div_iff₀ had).mpr hsmall)
  let m : ℕ := ⌈t_raw⌉₊
  have hm_ge : t_raw ≤ (m : ℝ) := Nat.le_ceil t_raw
  have hm_lt : (m : ℝ) < t_raw + 1 :=
    Nat.ceil_lt_add_one ((Nat.cast_nonneg (M0 + K0)).trans_lt hraw).le
  have hmK : M0 + K0 ≤ m := Nat.le_of_lt (Nat.cast_lt.mp (hraw.trans_le hm_ge))
  have hξn : ‖q ^ m * α0 * (c - q)‖ = ‖q‖ ^ m * (‖α0‖ * ‖c - q‖) := by
    rw [norm_mul, norm_mul, norm_pow, mul_assoc]
  have hlo : R1 ≤ ‖q ^ m * α0 * (c - q)‖ := by
    rw [hξn, ← div_le_iff₀ had]
    refine (Real.log_le_log_iff (div_pos hR1 had) (pow_pos hqpos m)).mp ?_
    rw [Real.log_pow]; exact (div_le_iff₀ hlogq).mp hm_ge
  have hhi : ‖q ^ m * α0 * (c - q)‖ < ‖q‖ * R1 := by
    rw [hξn, ← lt_div_iff₀ had, mul_div_assoc]
    refine (Real.log_lt_log_iff (pow_pos hqpos m) (mul_pos hqpos (div_pos hR1 had))).mp ?_
    rw [Real.log_pow, Real.log_mul hqpos.ne' (div_pos hR1 had).ne']
    have := (lt_div_iff₀ hlogq).mp (show (m : ℝ) - 1 < t_raw by linarith only [hm_lt])
    linarith only [this]
  exact ⟨m, m - K0, by omega, by omega, hlo, hhi.le.trans hR2, hm_ge, hm_lt⟩

private theorem bicycle_prefix_orbit_le {n : ℕ} (hn : 2 ≤ n) {q : ℂ} (hq1 : 1 < ‖q‖)
    {P0 A B : List ℤ} (hP0 : ∀ d ∈ P0, d ∈ diffDigits n)
    (hA : ∀ d ∈ A, d ∈ diffDigits n) (hB : ∀ d ∈ B, d ∈ diffDigits n)
    (hfixA : invBranchWord q A (invBranchWord q P0 1) = invBranchWord q P0 1)
    (hfixB : invBranchWord q B (invBranchWord q P0 1) = invBranchWord q P0 1)
    (K0 a b : ℕ) {s : List ℤ} (hs : ∀ d ∈ s, d ∈ diffDigits n) (hslen : s.length ≤ K0)
    (p r : List ℤ) (hpr : p ++ r = P0 ++ repeatWord A a ++ repeatWord B b ++ s) :
    ‖invBranchWord q p 1‖ ≤ (1 + ‖invBranchWord q P0 1‖ + ((n : ℝ) - 1) / (‖q‖ - 1)) *
      ‖q‖ ^ (P0.length + A.length + B.length + K0) := by
  set v : ℂ := invBranchWord q P0 1
  have hn1 : 1 ≤ n := by omega
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hKnn : 0 ≤ ((n : ℝ) - 1) / (‖q‖ - 1) :=
    div_nonneg (by linarith only [hn2r]) (sub_pos.mpr hq1).le
  have hstep : ∀ u : List ℤ, (∀ d ∈ u, d ∈ diffDigits n) →
      u.length ≤ P0.length + A.length + B.length + K0 → ∀ w0 : ℂ, ‖w0‖ ≤ 1 + ‖v‖ →
        ‖invBranchWord q u w0‖ ≤
          (1 + ‖v‖ + ((n : ℝ) - 1) / (‖q‖ - 1)) *
            ‖q‖ ^ (P0.length + A.length + B.length + K0) := fun u hu hulen w0 hw0 =>
    (prefix_orbit_norm_le q hq1 hn1 u hu w0).trans
      (mul_le_mul (by linarith only [hw0]) (pow_le_pow_right₀ hq1.le hulen)
        (by positivity) (by linarith only [norm_nonneg v, hKnn]))
  have hrep : ∀ u : List ℤ, (∀ d ∈ u, d ∈ diffDigits n) → invBranchWord q u v = v →
      ∀ k : ℕ, ∀ p1 : List ℤ, p1.IsPrefix (repeatWord u k) →
        ∃ t : List ℤ, (∀ d ∈ t, d ∈ diffDigits n) ∧ t.length ≤ u.length ∧
          invBranchWord q p1 v = invBranchWord q t v := by
    intro u hu hfix k
    induction k with
    | zero =>
        intro p1 ⟨_, h⟩
        rcases (List.append_eq_nil_iff.mp h).1 with rfl
        exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), Nat.zero_le _, rfl⟩
    | succ k ih =>
        intro p1 ⟨r1, hr1⟩
        rw [repeatWord] at hr1
        rcases List.append_eq_append_iff.mp hr1 with ⟨m, hm1, _⟩ | ⟨m, hm1, hm2⟩
        · exact ih p1 ⟨m, hm1.symm⟩
        · refine ⟨m, fun d hd => hu d (hm2.symm ▸ List.mem_append_left r1 hd), ?_,
            by rw [hm1, invBranchWord_append, repeatWord_fixed q u v hfix k]⟩
          have := congrArg List.length hm2; simp only [List.length_append] at this; omega
  rcases List.append_eq_append_iff.mp hpr with ⟨m1, hm1, _⟩ | ⟨m1, hm1, hm2⟩
  · rcases List.append_eq_append_iff.mp hm1.symm with ⟨m2, hm2, _⟩ | ⟨m2, hm2, hm3⟩
    · rcases List.append_eq_append_iff.mp hm2.symm with ⟨m3, hm3, _⟩ | ⟨m3, hm3, hm4⟩
      · refine hstep p (fun d hd => hP0 d (hm3.symm ▸ List.mem_append_left m3 hd)) ?_ 1
          (by rw [norm_one]; linarith only [norm_nonneg v])
        have := congrArg List.length hm3; simp only [List.length_append] at this; omega
      · rcases hrep A hA hfixA a m3 ⟨_, hm4.symm⟩ with ⟨t, ht, htl, hteq⟩
        rw [hm3, invBranchWord_append, hteq]
        exact hstep t ht (by omega) v (by linarith only [norm_nonneg v])
    · rcases hrep B hB hfixB b m2 ⟨_, hm3.symm⟩ with ⟨t, ht, htl, hteq⟩
      rw [hm2, invBranchWord_append, invBranchWord_append, repeatWord_fixed q A v hfixA a, hteq]
      exact hstep t ht (by omega) v (by linarith only [norm_nonneg v])
  · rw [hm1, invBranchWord_append, invBranchWord_append, invBranchWord_append,
      repeatWord_fixed q A v hfixA a, repeatWord_fixed q B v hfixB b]
    refine hstep m1 (fun d hd => hs d (hm2.symm ▸ List.mem_append_left r hd)) ?_ v
      (by linarith only [norm_nonneg v])
    have := congrArg List.length hm2; simp only [List.length_append] at this; omega

private theorem bicycle_word_taylor {n : ℕ} {q c : ℂ} (hq1 : 1 < ‖q‖)
    {P0 A B s : List ℤ} (hP0 : ∀ d ∈ P0, d ∈ diffDigits n)
    (hA : ∀ d ∈ A, d ∈ diffDigits n) (hB : ∀ d ∈ B, d ∈ diffDigits n)
    (hs : ∀ d ∈ s, d ∈ diffDigits n) (hAlen : 1 ≤ A.length) (hBlen : 1 ≤ B.length)
    (hfixA : invBranchWord q A (invBranchWord q P0 1) = invBranchWord q P0 1)
    (hfixB : invBranchWord q B (invBranchWord q P0 1) = invBranchWord q P0 1)
    {a b m L K0 j : ℕ} (hmL : m = L + K0) (hLj : a * A.length + b * B.length = L + j)
    {Borb : ℝ} (hBorb : 0 ≤ Borb)
    (horb : ∀ p r : List ℤ, p ++ r = P0 ++ repeatWord A a ++ repeatWord B b ++ s →
      ‖invBranchWord q p 1‖ ≤ Borb)
    (hWδ : ((P0 ++ repeatWord A a ++ repeatWord B b ++ s).length : ℝ) * ‖c - q‖ ≤ Real.log 2) :
    let v := invBranchWord q P0 1
    let cA := invBranchDeriv q A 0 v / (q ^ A.length - 1)
    let cB := invBranchDeriv q B 0 v / (q ^ B.length - 1)
    let α0 := invBranchDeriv q P0 0 1 + cA
    let W := P0 ++ repeatWord A a ++ repeatWord B b ++ s
    (∀ d ∈ W, d ∈ diffDigits n) ∧
    W.length = P0.length + L + (j + s.length) ∧
    invBranchWord q W 1 = invBranchWord q s v ∧
    ‖invBranchWord c W 1 -
        (invBranchWord q s v + q ^ (j + s.length) * q⁻¹ ^ K0 * (q ^ m * α0 * (c - q)))‖ ≤
      ‖q ^ s.length * (q ^ (b * B.length) * (cB - cA) - cB) + invBranchDeriv q s 0 v‖ * ‖c - q‖ +
        2 * Borb * (‖q‖ ^ W.length * ‖c - q‖) * ((W.length : ℝ) ^ 2 * ‖c - q‖) := by
  intro v cA cB α0 W
  have hq0 : q ≠ 0 := fun h => by rw [h, norm_zero] at hq1; linarith only [hq1]
  have hpow_ne : ∀ k : ℕ, 1 ≤ k → q ^ k - 1 ≠ 0 := fun k hk h => by
    have h1 : ‖q‖ ^ k = 1 := by rw [← norm_pow, eq_of_sub_eq_zero h, norm_one]
    linarith only [h1, one_lt_pow₀ hq1 (show k ≠ 0 by omega)]
  have hW_d : ∀ d ∈ W, d ∈ diffDigits n := by
    intro d hd; simp only [W, List.mem_append] at hd
    rcases hd with ((h1 | h2) | h3) | h4
    · exact hP0 d h1
    · exact repeatWord_mem hA a d h2
    · exact repeatWord_mem hB b d h3
    · exact hs d h4
  have hW_len : W.length = P0.length + L + (j + s.length) := by
    simp only [W, List.length_append, repeatWord_length]; omega
  have hW_q : invBranchWord q W 1 = invBranchWord q s v := by
    simp only [W, invBranchWord_append, v, repeatWord_fixed q A _ hfixA a,
      repeatWord_fixed q B _ hfixB b]
  have hd1 : invBranchDeriv q (P0 ++ repeatWord A a) 0 1 = q ^ (a * A.length) * α0 - cA := by
    rw [invBranchDeriv_append, repeatWord_deriv q A v hfixA (hpow_ne _ hAlen) _ a]
  have hd2 : invBranchDeriv q (P0 ++ repeatWord A a ++ repeatWord B b) 0 1 =
      q ^ (L + j) * α0 + (q ^ (b * B.length) * (cB - cA) - cB) := by
    rw [invBranchDeriv_append, invBranchWord_append, repeatWord_fixed q A v hfixA a, hd1,
      repeatWord_deriv q B v hfixB (hpow_ne _ hBlen) _ b]
    have hp : q ^ (b * B.length) * q ^ (a * A.length) = q ^ (L + j) := by
      rw [← pow_add, add_comm, ← hLj]
    rw [show q ^ (b * B.length) * (q ^ (a * A.length) * α0 - cA + cB) - cB =
      q ^ (b * B.length) * q ^ (a * A.length) * α0 + (q ^ (b * B.length) * (cB - cA) - cB) by ring,
      hp]
  have hd3 : invBranchDeriv q W 0 1 = q ^ (L + j + s.length) * α0 +
      (q ^ s.length * (q ^ (b * B.length) * (cB - cA) - cB) + invBranchDeriv q s 0 v) := by
    simp only [W]
    rw [invBranchDeriv_append, invBranchWord_append, invBranchWord_append,
      repeatWord_fixed q A v hfixA a, repeatWord_fixed q B v hfixB b, invBranchDeriv_linear, hd2]
    have hp : q ^ s.length * q ^ (L + j) = q ^ (L + j + s.length) := by rw [← pow_add, add_comm]
    rw [show q ^ s.length * (q ^ (L + j) * α0 + (q ^ (b * B.length) * (cB - cA) - cB)) +
        invBranchDeriv q s 0 v = q ^ s.length * q ^ (L + j) * α0 +
        (q ^ s.length * (q ^ (b * B.length) * (cB - cA) - cB) + invBranchDeriv q s 0 v) by ring, hp]
  have hmain : q ^ (L + j + s.length) * α0 * (c - q) =
      q ^ (j + s.length) * q⁻¹ ^ K0 * (q ^ m * α0 * (c - q)) := by
    rw [hmL, inv_pow, pow_add q L K0, pow_add q (L + j) s.length, pow_add q L j, pow_add q j]
    have hcan : (q ^ K0)⁻¹ * q ^ K0 = 1 := inv_mul_cancel₀ (pow_ne_zero K0 hq0)
    calc q ^ L * q ^ j * q ^ s.length * α0 * (c - q)
        = q ^ j * q ^ s.length * 1 * (q ^ L * α0 * (c - q)) := by ring
      _ = q ^ j * q ^ s.length * ((q ^ K0)⁻¹ * q ^ K0) * (q ^ L * α0 * (c - q)) := by rw [hcan]
      _ = q ^ j * q ^ s.length * (q ^ K0)⁻¹ * (q ^ L * q ^ K0 * α0 * (c - q)) := by ring
  have hMpow : (max 1 (max ‖q‖ ‖c‖)) ^ W.length ≤ 2 * ‖q‖ ^ W.length := by
    have hδnn : 0 ≤ ‖c - q‖ := norm_nonneg _
    have hc_le : max 1 (max ‖q‖ ‖c‖) ≤ ‖q‖ * (1 + ‖c - q‖) := by
      have h1 : ‖c‖ ≤ ‖q‖ + ‖c - q‖ := by simpa only [add_sub_cancel] using norm_add_le q (c - q)
      exact max_le (by nlinarith only [hq1, hδnn])
        (max_le (by nlinarith only [hq1, hδnn]) (by nlinarith only [h1, hq1, hδnn]))
    have h1p : (1 + ‖c - q‖) ^ W.length ≤ 2 := by
      refine (Real.log_le_log_iff (pow_pos (by linarith only [hδnn]) _) two_pos).mp ?_
      rw [Real.log_pow]
      have hlg : Real.log (1 + ‖c - q‖) ≤ ‖c - q‖ := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + ‖c - q‖ by linarith only [hδnn])
        linarith only [this]
      exact (mul_le_mul_of_nonneg_left hlg (Nat.cast_nonneg _)).trans hWδ
    calc (max 1 (max ‖q‖ ‖c‖)) ^ W.length
        ≤ (‖q‖ * (1 + ‖c - q‖)) ^ W.length := pow_le_pow_left₀ (by positivity) hc_le _
      _ = (1 + ‖c - q‖) ^ W.length * ‖q‖ ^ W.length := by rw [mul_pow, mul_comm]
      _ ≤ 2 * ‖q‖ ^ W.length := mul_le_mul_of_nonneg_right h1p (by positivity)
  have hrem : ‖invBranchWord c W 1 - invBranchWord q W 1 - invBranchDeriv q W 0 1 * (c - q)‖ ≤
      2 * Borb * (‖q‖ ^ W.length * ‖c - q‖) * ((W.length : ℝ) ^ 2 * ‖c - q‖) := by
    have h1 := ((invBranchWord_taylor_rem q c W 1 hBorb horb).2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMpow (by positivity)) (sq_nonneg _))
    linarith only [h1, (show (W.length : ℝ) ^ 2 * Borb * (2 * ‖q‖ ^ W.length) * ‖c - q‖ ^ 2 =
      2 * Borb * (‖q‖ ^ W.length * ‖c - q‖) * ((W.length : ℝ) ^ 2 * ‖c - q‖) by ring)]
  refine ⟨hW_d, hW_len, hW_q, ?_⟩
  set err : ℂ := q ^ s.length * (q ^ (b * B.length) * (cB - cA) - cB) + invBranchDeriv q s 0 v
  have hid : invBranchWord c W 1 -
      (invBranchWord q s v + q ^ (j + s.length) * q⁻¹ ^ K0 * (q ^ m * α0 * (c - q))) =
      err * (c - q) +
        (invBranchWord c W 1 - invBranchWord q W 1 - invBranchDeriv q W 0 1 * (c - q)) := by
    rw [← hW_q, hd3, add_mul, ← hmain]; dsimp only [err]; ring
  rw [hid, ← norm_mul]
  exact (norm_add_le _ _).trans (add_le_add le_rfl hrem)

private theorem trap_of_zlin_approx {n : ℕ} (hn : 2 ≤ n) {q c w z : ℂ} (hq1 : 1 < ‖q‖)
    (hqy : q.im ≠ 0) (hδy : ‖c - q‖ ≤ |q.im| / 2) (hδ4 : ‖c - q‖ ≤ 1 / 4) {μ : ℝ}
    (hcov2 : |coordL2 q z| < (n : ℝ) - 1 / 2 - μ)
    (hcov1 : |coordL1 q z| < ((n : ℝ) - 1 / 2 - |q.re|) / ‖q‖ ^ 2 - μ)
    (he2 : ‖q‖ ^ 2 / |q.im| * ‖w - z‖ +
      2 * ((2 * ‖q‖ + |q.im|) * |q.im| + ‖q‖ ^ 2) / q.im ^ 2 * ‖w‖ * ‖c - q‖ ≤ μ)
    (he1 : ‖q‖ / |q.im| * ‖w - z‖ + 2 * (‖q‖ + |q.im|) / q.im ^ 2 * ‖w‖ * ‖c - q‖ +
      8 * (n : ℝ) * ‖q‖ * ‖c - q‖ ≤ μ) :
    w ∈ canonicalTrap n c := by
  rcases coord_diff_le hqy hδy w z with ⟨_, hcd1, hcd2⟩
  have hVd := trapV_diff_le hn hq1 hδ4
  refine ⟨?_, ?_⟩
  · have htri : |coordL2 c w| ≤ |coordL2 q z| + |coordL2 c w - coordL2 q z| := by
      simpa only [add_sub_cancel] using abs_add_le (coordL2 q z) (coordL2 c w - coordL2 q z)
    linarith only [htri, hcov2, hcd2, he2]
  · have htri : |coordL1 c w| ≤ |coordL1 q z| + |coordL1 c w - coordL1 q z| := by
      simpa only [add_sub_cancel] using abs_add_le (coordL1 q z) (coordL1 c w - coordL1 q z)
    have hvtri : ((n : ℝ) - 1 / 2 - |q.re|) / ‖q‖ ^ 2 - ((n : ℝ) - 1 / 2 - |c.re|) / ‖c‖ ^ 2 ≤
        |((n : ℝ) - 1 / 2 - |c.re|) / ‖c‖ ^ 2 - ((n : ℝ) - 1 / 2 - |q.re|) / ‖q‖ ^ 2| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith only [htri, hcov1, hcd1, hvtri, hVd, he1]

private theorem trap_box_norm_le {n : ℕ} (hn : 2 ≤ n) {q c w : ℂ} (hq1 : 1 < ‖q‖)
    (hqy : q.im ≠ 0) (hc1 : 1 < ‖c‖) (hδy : ‖c - q‖ ≤ |q.im| / 2) (hδ4 : ‖c - q‖ ≤ 1 / 4)
    {L1 : ℝ} (hL1 : (n : ℝ) - 1 / 2 ≤ L1)
    (hw1 : |coordL1 c w| < L1) (hw2 : |coordL2 c w| < L1 + ((n : ℝ) - 1)) :
    ‖w‖ ≤ 2 * (L1 + (n : ℝ)) * (‖q‖ + 1) := by
  rcases coord_diff_le hqy hδy 0 0 with ⟨hcy, _, _⟩
  have hid := coord_norm_sq hcy w
  have hc_le : ‖c‖ ≤ ‖q‖ + 1 := by
    have h1 : ‖c‖ ≤ ‖q‖ + ‖c - q‖ := by simpa only [add_sub_cancel] using norm_add_le q (c - q)
    linarith only [h1, hδ4]
  set L2 : ℝ := L1 + (n : ℝ)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL2p : 0 < L2 := by linarith only [hL1, hn2]
  have h1 : |coordL1 c w| ≤ L2 := by linarith only [hw1, hn2]
  have h2 : |coordL2 c w| ≤ L2 := by linarith only [hw2]
  have hsq1 : coordL1 c w ^ 2 ≤ L2 ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hL2p])
  have hsq2 : coordL2 c w ^ 2 ≤ L2 ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hL2p])
  have hmid : -2 * c.re * coordL1 c w * coordL2 c w ≤ 2 * ‖c‖ * L2 ^ 2 :=
    (le_abs_self _).trans (by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, sq, ← mul_assoc]
      exact mul_le_mul (mul_le_mul
        (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm c) two_pos.le) h1
        (abs_nonneg _) (by positivity)) h2 (abs_nonneg _) (by positivity))
  have h3 : ‖w‖ ^ 2 ≤ (‖c‖ ^ 2 + 2 * ‖c‖ + 1) * L2 ^ 2 :=
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hc1.le)).trans
      (by nlinarith only [hid, mul_le_mul_of_nonneg_left hsq1 (sq_nonneg ‖c‖), hmid, hsq2])
  have h4 : (‖c‖ + 1) ^ 2 ≤ (2 * (‖q‖ + 1)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hc_le, hq1]) 2
  have hnsq : ‖w‖ ^ 2 ≤ (2 * L2 * (‖q‖ + 1)) ^ 2 := by nlinarith only [h3, h4, sq_nonneg L2]
  have hBp : 0 < 2 * L2 * (‖q‖ + 1) := by positivity
  exact le_of_not_gt (fun hgt => by nlinarith only [hnsq, hgt, hBp])

private theorem log_depth_lower_of_exp {q c : ℂ} (hq1 : 1 < ‖q‖) (hδ0 : 0 < ‖c - q‖)
    {cs : ℝ} (hcs : 0 < cs) {d : ℕ} (hlow : cs * ‖q‖⁻¹ ^ d ≤ ‖c - q‖) :
    Real.log (1 / ‖c - q‖) / Real.log ‖q‖ - (|Real.log cs| / Real.log ‖q‖ + 1) ≤ (d : ℝ) := by
  have hqpos : 0 < ‖q‖ := zero_lt_one.trans hq1
  have hlogq : 0 < Real.log ‖q‖ := Real.log_pos hq1
  have h1 : cs / ‖c - q‖ ≤ ‖q‖ ^ d := by
    rw [div_le_iff₀ hδ0]
    have hm := mul_le_mul_of_nonneg_left hlow (pow_nonneg hqpos.le d)
    rwa [inv_pow, mul_comm cs, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hqpos.ne'),
      one_mul] at hm
  have h2 := Real.log_le_log (div_pos hcs hδ0) h1
  rw [Real.log_pow, Real.log_div hcs.ne' hδ0.ne'] at h2
  have h3 := (div_le_iff₀ hlogq).mpr h2
  have h4 : -|Real.log cs| / Real.log ‖q‖ ≤ Real.log cs / Real.log ‖q‖ :=
    div_le_div_of_nonneg_right (neg_abs_le _) hlogq.le
  rw [one_div, Real.log_inv, neg_div]; rw [sub_div] at h3; rw [neg_div] at h4
  linarith only [h3, h4]

private theorem bicycle_punctured_point {n : ℕ} (hn : 2 ≤ n) {q c : ℂ}
    (hclens : c ∈ canonicalLens n) (hq1 : 1 < ‖q‖) (hqy : q.im ≠ 0)
    {P0 A B : List ℤ} (hP0 : ∀ d ∈ P0, d ∈ diffDigits n)
    (hA : ∀ d ∈ A, d ∈ diffDigits n) (hB : ∀ d ∈ B, d ∈ diffDigits n)
    (hAlen : 1 ≤ A.length) (hBlen : 1 ≤ B.length) (hcop : Nat.Coprime A.length B.length)
    (hfixA : invBranchWord q A (invBranchWord q P0 1) = invBranchWord q P0 1)
    (hfixB : invBranchWord q B (invBranchWord q P0 1) = invBranchWord q P0 1)
    (hα : invBranchDeriv q P0 0 1 +
      invBranchDeriv q A 0 (invBranchWord q P0 1) / (q ^ A.length - 1) ≠ 0)
    {K0 : ℕ} {R1 R2 μ : ℝ} (hR1 : 0 < R1) (hR2 : ‖q‖ * R1 < R2) (hμ : 0 < μ)
    {cover : List (ℕ × List ℤ)}
    (hcov_words : ∀ p ∈ cover, (∀ d ∈ p.2, d ∈ diffDigits n) ∧ p.1 + p.2.length ≤ K0)
    (hcov_ann : ∀ ξ : ℂ, R1 ≤ ‖ξ‖ → ‖ξ‖ ≤ R2 → ∃ p ∈ cover,
      |coordL2 q (invBranchWord q p.2 (invBranchWord q P0 1) +
        q ^ (p.1 + p.2.length) * q⁻¹ ^ K0 * ξ)| < (n : ℝ) - 1 / 2 - μ ∧
      |coordL1 q (invBranchWord q p.2 (invBranchWord q P0 1) +
        q ^ (p.1 + p.2.length) * q⁻¹ ^ K0 * ξ)| <
        ((n : ℝ) - 1 / 2 - |q.re|) / ‖q‖ ^ 2 - μ)
    {Borb Clin Kcoord1 Kcoord2 Ktrap Kzb N0 Kquad : ℝ}
    (hBorb_pos : 1 ≤ Borb)
    (hBorb_ge : ((n : ℝ) - 1) / (‖q‖ - 1) * ‖q‖ ≤ Borb)
    (hword_orb : ∀ a b : ℕ, ∀ s : List ℤ, (∀ d ∈ s, d ∈ diffDigits n) → s.length ≤ K0 →
      ∀ p r : List ℤ, p ++ r = P0 ++ repeatWord A a ++ repeatWord B b ++ s →
        ‖invBranchWord q p 1‖ ≤ Borb)
    (hClin : ‖q‖ ^ K0 * (‖q‖ ^ (A.length * B.length) *
        ‖invBranchDeriv q B 0 (invBranchWord q P0 1) / (q ^ B.length - 1) -
          invBranchDeriv q A 0 (invBranchWord q P0 1) / (q ^ A.length - 1)‖ +
        ‖invBranchDeriv q B 0 (invBranchWord q P0 1) / (q ^ B.length - 1)‖) +
      (K0 : ℝ) * Borb * ‖q‖ ^ K0 ≤ Clin)
    (hKc1 : Kcoord1 = 2 * ((2 * ‖q‖ + |q.im|) * |q.im| + ‖q‖ ^ 2) / q.im ^ 2)
    (hKc2 : Kcoord2 = ‖q‖ ^ 2 / |q.im|)
    (hKtrap : Ktrap = 8 * (n : ℝ) * ‖q‖)
    (hKzb : Borb + ‖q‖ ^ K0 * R2 + 1 ≤ Kzb)
    (hN0 : (P0.length + K0 + 1 : ℝ) + max 0 (Real.log (R2 /
      ‖invBranchDeriv q P0 0 1 +
        invBranchDeriv q A 0 (invBranchWord q P0 1) / (q ^ A.length - 1)‖) /
      Real.log ‖q‖) ≤ N0)
    (hKquad : 2 * Borb * (‖q‖ ^ (P0.length + K0 + 1) * (R2 /
      ‖invBranchDeriv q P0 0 1 +
        invBranchDeriv q A 0 (invBranchWord q P0 1) / (q ^ A.length - 1)‖)) *
      (2 * N0 ^ 2 + 8 / (Real.log ‖q‖) ^ 2) ≤ Kquad)
    (hδ0 : 0 < ‖c - q‖) (hδhalf : ‖c - q‖ < 1 / 2)
    (hδy : ‖c - q‖ ≤ |q.im| / 2) (hδ4 : ‖c - q‖ ≤ 1 / 4)
    (hδlarge : ‖q‖ ^ (A.length * B.length + K0) *
      (‖invBranchDeriv q P0 0 1 +
        invBranchDeriv q A 0 (invBranchWord q P0 1) / (q ^ A.length - 1)‖ * ‖c - q‖) < R1)
    (hδlin : Kcoord2 * (Clin * ‖c - q‖) < μ / 4)
    (hδquad : Kcoord2 * (Kquad * Real.sqrt ‖c - q‖) < μ / 4)
    (hδtail : (Kcoord1 * Kzb + Ktrap) * ‖c - q‖ < μ / 4)
    (hδw : Real.sqrt ‖c - q‖ ≤ Real.log 2 / (N0 + 2 / Real.log ‖q‖ + 1)) :
    ∃ k : ℕ, IsCapturedAtDepth n c k ∧
      |(k : ℝ) - Real.log (1 / ‖c - q‖) / Real.log ‖q‖| ≤
        |Real.log (R1 / ‖invBranchDeriv q P0 0 1 +
          invBranchDeriv q A 0 (invBranchWord q P0 1) / (q ^ A.length - 1)‖)| /
          Real.log ‖q‖ + (P0.length + K0 + 2 : ℝ) := by
  set v : ℂ := invBranchWord q P0 1
  set cA : ℂ := invBranchDeriv q A 0 v / (q ^ A.length - 1)
  set cB : ℂ := invBranchDeriv q B 0 v / (q ^ B.length - 1)
  set α0 : ℂ := invBranchDeriv q P0 0 1 + cA
  have hαp : 0 < ‖α0‖ := norm_pos_iff.mpr hα
  have hlogq : 0 < Real.log ‖q‖ := Real.log_pos hq1
  have hqyp : 0 < |q.im| := abs_pos.mpr hqy
  have hBorb0 : 0 ≤ Borb := zero_le_one.trans hBorb_pos
  have hR12 : R1 < R2 := (lt_mul_of_one_lt_left hR1 hq1).trans hR2
  obtain ⟨m, L, hmL, hLge, hξ_lo, hξ_hi, hm_ge, hm_lt⟩ :=
    scale_annulus_ceil hq1 hR1 hR2.le hαp hδ0 (A.length * B.length) K0 hδlarge
  set ξ : ℂ := q ^ m * α0 * (c - q)
  rcases hcov_ann ξ hξ_lo hξ_hi with ⟨⟨j, s⟩, hps_mem, hcov2, hcov1⟩
  rcases hcov_words (j, s) hps_mem with ⟨hs_dig, hjs_le⟩
  dsimp only at hs_dig hjs_le
  rcases frobenius_coprime hAlen hBlen hcop (L + j) (by omega) with ⟨a, b, hbp, hLj⟩
  set W : List ℤ := P0 ++ repeatWord A a ++ repeatWord B b ++ s
  have hWlen_eq : W.length = P0.length + L + (j + s.length) := by
    simp only [W, List.length_append, repeatWord_length]; omega
  have hlog_sp : Real.log (R1 / (‖α0‖ * ‖c - q‖)) / Real.log ‖q‖ =
      Real.log (R1 / ‖α0‖) / Real.log ‖q‖ + Real.log (1 / ‖c - q‖) / Real.log ‖q‖ := by
    rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]; congr 2; ring
  have hN0_pos : 0 < N0 := lt_of_lt_of_le (by positivity) hN0
  have hW_up : (W.length : ℝ) ≤ N0 + Real.log (1 / ‖c - q‖) / Real.log ‖q‖ := by
    have h1 : (W.length : ℝ) ≤ (P0.length : ℝ) + (m : ℝ) := by
      exact_mod_cast (show W.length ≤ P0.length + m by omega)
    have h2 : Real.log (R1 / ‖α0‖) / Real.log ‖q‖ ≤ max 0 (Real.log (R2 / ‖α0‖) / Real.log ‖q‖) :=
      (div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right hR12.le hαp.le)) hlogq.le).trans (le_max_right _ _)
    linarith only [h1, hm_lt, hlog_sp, h2, hN0]
  obtain ⟨hls1, hls2⟩ := log_inv_sqrt_bounds hδ0 (by linarith only [hδhalf])
  have hs0 : 0 < Real.sqrt ‖c - q‖ := Real.sqrt_pos.mpr hδ0
  have hs1 : Real.sqrt ‖c - q‖ ≤ 1 := Real.sqrt_le_one.mpr (by linarith only [hδhalf])
  have hWδ : (W.length : ℝ) * ‖c - q‖ ≤ Real.log 2 := by
    have hWs : (W.length : ℝ) * Real.sqrt ‖c - q‖ ≤ N0 + 2 / Real.log ‖q‖ :=
      (mul_le_mul_of_nonneg_right hW_up hs0.le).trans (by
        rw [add_mul, div_mul_eq_mul_div]
        exact add_le_add (mul_le_of_le_one_right hN0_pos.le hs1)
          (div_le_div_of_nonneg_right hls1 hlogq.le))
    have hden : 0 < N0 + 2 / Real.log ‖q‖ + 1 := by positivity
    calc (W.length : ℝ) * ‖c - q‖
        = (W.length : ℝ) * Real.sqrt ‖c - q‖ * Real.sqrt ‖c - q‖ := by
          rw [mul_assoc, Real.mul_self_sqrt hδ0.le]
      _ ≤ (N0 + 2 / Real.log ‖q‖) * (Real.log 2 / (N0 + 2 / Real.log ‖q‖ + 1)) :=
          mul_le_mul hWs hδw hs0.le (by positivity)
      _ ≤ Real.log 2 := by
          rw [← mul_div_assoc, div_le_iff₀ hden]
          nlinarith only [hden, Real.log_pos (one_lt_two : (1 : ℝ) < 2)]
  obtain ⟨hW_dig, _, hW_q, htay⟩ := bicycle_word_taylor hq1 hP0 hA hB hs_dig hAlen hBlen
    hfixA hfixB hmL hLj.symm hBorb0 (hword_orb a b s hs_dig (by omega)) hWδ
  set z_lin : ℂ := invBranchWord q s v + q ^ (j + s.length) * q⁻¹ ^ K0 * ξ
  have hlin_le : ‖q ^ s.length * (q ^ (b * B.length) * (cB - cA) - cB) +
      invBranchDeriv q s 0 v‖ ≤ Clin := by
    have hsK : s.length ≤ K0 := by omega
    have hts := (invBranchWord_taylor_rem q q s v hBorb0 (fun p r hpr => by
      simpa only [invBranchWord_append] using hword_orb 0 0 s hs_dig hsK (P0 ++ p) r
        (by simp [repeatWord, ← hpr, List.append_assoc]))).1
    rw [max_self, max_eq_right hq1.le] at hts
    have hds : ‖invBranchDeriv q s 0 v‖ ≤ (K0 : ℝ) * Borb * ‖q‖ ^ K0 :=
      hts.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hsK) hBorb0)
        (pow_le_pow_right₀ hq1.le hsK) (by positivity) (by positivity))
    have ht1 : ‖q ^ s.length * (q ^ (b * B.length) * (cB - cA) - cB)‖ ≤
        ‖q‖ ^ K0 * (‖q‖ ^ (A.length * B.length) * ‖cB - cA‖ + ‖cB‖) := by
      rw [norm_mul, norm_pow]
      refine mul_le_mul (pow_le_pow_right₀ hq1.le hsK) ((norm_sub_le _ _).trans
        (add_le_add ?_ le_rfl)) (norm_nonneg _) (by positivity)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hq1.le (Nat.mul_le_mul_right _ hbp.le)) (norm_nonneg _)
    linarith only [norm_add_le (q ^ s.length * (q ^ (b * B.length) * (cB - cA) - cB))
      (invBranchDeriv q s 0 v), ht1, hds, hClin]
  have hquad_le : 2 * Borb * (‖q‖ ^ W.length * ‖c - q‖) * ((W.length : ℝ) ^ 2 * ‖c - q‖) ≤
      Kquad * Real.sqrt ‖c - q‖ := by
    have hqWδ : ‖q‖ ^ W.length * ‖c - q‖ ≤ ‖q‖ ^ (P0.length + K0 + 1) * (R2 / ‖α0‖) := by
      have hqm : ‖q‖ ^ m * ‖c - q‖ ≤ R2 / ‖α0‖ := (le_div_iff₀ hαp).mpr
        (by simpa only [ξ, norm_mul, norm_pow, mul_assoc, mul_comm ‖c - q‖] using hξ_hi)
      calc ‖q‖ ^ W.length * ‖c - q‖
          ≤ ‖q‖ ^ (P0.length + K0 + 1 + m) * ‖c - q‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1.le (by omega)) hδ0.le
        _ = ‖q‖ ^ (P0.length + K0 + 1) * (‖q‖ ^ m * ‖c - q‖) := by rw [pow_add, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left hqm (by positivity)
    have hsq : (W.length : ℝ) ^ 2 ≤
        2 * N0 ^ 2 + 2 * (Real.log (1 / ‖c - q‖)) ^ 2 / (Real.log ‖q‖) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hW_up 2
      have h2 := sq_nonneg (N0 - Real.log (1 / ‖c - q‖) / Real.log ‖q‖)
      rw [mul_div_assoc, ← div_pow]; nlinarith only [h1, h2]
    have hN2s : (W.length : ℝ) ^ 2 * Real.sqrt ‖c - q‖ ≤ 2 * N0 ^ 2 + 8 / (Real.log ‖q‖) ^ 2 :=
      (mul_le_mul_of_nonneg_right hsq hs0.le).trans (by
        rw [add_mul, div_mul_eq_mul_div]
        have h2d := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hls2 two_pos.le)
          (sq_nonneg (Real.log ‖q‖))
        have h1d := mul_le_of_le_one_right (mul_nonneg two_pos.le (sq_nonneg N0)) hs1
        rw [← mul_assoc] at h2d; linarith only [h1d, h2d])
    have hN2δ : (W.length : ℝ) ^ 2 * ‖c - q‖ ≤
        (2 * N0 ^ 2 + 8 / (Real.log ‖q‖) ^ 2) * Real.sqrt ‖c - q‖ := by
      conv_lhs => rw [← Real.mul_self_sqrt hδ0.le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hN2s hs0.le
    calc 2 * Borb * (‖q‖ ^ W.length * ‖c - q‖) * ((W.length : ℝ) ^ 2 * ‖c - q‖)
        ≤ 2 * Borb * (‖q‖ ^ (P0.length + K0 + 1) * (R2 / ‖α0‖)) *
            ((2 * N0 ^ 2 + 8 / (Real.log ‖q‖) ^ 2) * Real.sqrt ‖c - q‖) :=
          have hRp : 0 < R2 := hR1.trans hR12
          mul_le_mul (mul_le_mul_of_nonneg_left hqWδ (by positivity)) hN2δ
            (by positivity) (by positivity)
      _ ≤ Kquad * Real.sqrt ‖c - q‖ := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hKquad hs0.le
  have hKc2_p : 0 < Kcoord2 := by rw [hKc2]; positivity
  have hKc2_wd : Kcoord2 * ‖invBranchWord c W 1 - z_lin‖ < μ / 2 := by
    have hwd := htay.trans (add_le_add (mul_le_mul_of_nonneg_right hlin_le hδ0.le) hquad_le)
    linarith only [mul_le_mul_of_nonneg_left hwd hKc2_p.le, hδlin, hδquad]
  have htail : (Kcoord1 * ‖invBranchWord c W 1‖ + Ktrap) * ‖c - q‖ < μ / 2 := by
    have hKc1_p : 0 < Kcoord1 := by rw [hKc1]; positivity
    have hKc2_1 : 1 ≤ Kcoord2 := by
      rw [hKc2, one_le_div hqyp]; nlinarith only [hq1, Complex.abs_im_le_norm q]
    have hwd2 : ‖invBranchWord c W 1 - z_lin‖ < μ / 2 := by
      nlinarith only [hKc2_wd, hKc2_1, norm_nonneg (invBranchWord c W 1 - z_lin)]
    have hzn : ‖z_lin‖ ≤ Borb + ‖q‖ ^ K0 * R2 := (norm_add_le _ _).trans (add_le_add
      (hW_q ▸ hword_orb a b s hs_dig (by omega) W [] (List.append_nil W))
      (by rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv]
          refine mul_le_mul ?_ hξ_hi (norm_nonneg _) (by positivity)
          simpa only [mul_one] using mul_le_mul (pow_le_pow_right₀ hq1.le hjs_le)
            (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq1.le))
            (by positivity) (by positivity)))
    have hwn : ‖invBranchWord c W 1‖ ≤ Kzb + μ / 2 := by
      have ht : ‖invBranchWord c W 1‖ ≤ ‖invBranchWord c W 1 - z_lin‖ + ‖z_lin‖ := by
        simpa only [sub_add_cancel] using norm_add_le (invBranchWord c W 1 - z_lin) z_lin
      linarith only [ht, hzn, hwd2, hKzb]
    have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrat : (n : ℝ) - 5 / 2 ≤ 2 * (((n : ℝ) - 1) / (‖q‖ - 1) * ‖q‖) := by
      rw [div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (sub_pos.mpr hq1)]
      nlinarith only [hq1, hn2r]
    have hμK : μ ≤ 2 * Kzb := by
      have : 0 ≤ ‖q‖ ^ K0 * R2 := mul_nonneg (by positivity) (hR1.trans hR12).le
      linarith only [hcov2, abs_nonneg (coordL2 q z_lin), hrat, hBorb_ge, hKzb, this]
    have hkt0 : 0 ≤ Ktrap * ‖c - q‖ := by rw [hKtrap]; positivity
    have hkc : Kcoord1 * ‖c - q‖ < 1 / 2 := by
      nlinarith only [hμK, hδtail, hkt0, mul_nonneg hKc1_p.le hδ0.le, hμ]
    exact (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hwn hKc1_p.le) le_rfl) hδ0.le).trans_lt
      (by nlinarith only [hδtail, hkc, hμ])
  have htrap : invBranchWord c W 1 ∈ canonicalTrap n c := by
    refine trap_of_zlin_approx hn hq1 hqy hδy hδ4 hcov2 hcov1 ?_ ?_
    · rw [← hKc2, ← hKc1]
      have hkt0 : 0 ≤ Ktrap * ‖c - q‖ := by rw [hKtrap]; positivity
      linarith only [hKc2_wd, htail, hkt0, (show (Kcoord1 * ‖invBranchWord c W 1‖ + Ktrap) *
        ‖c - q‖ = Kcoord1 * ‖invBranchWord c W 1‖ * ‖c - q‖ + Ktrap * ‖c - q‖ by ring)]
    · have h1 : ‖q‖ / |q.im| * ‖invBranchWord c W 1 - z_lin‖ ≤
          Kcoord2 * ‖invBranchWord c W 1 - z_lin‖ := by
        rw [hKc2]; exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by nlinarith only [hq1]) hqyp.le) (norm_nonneg _)
      have h2 : 2 * (‖q‖ + |q.im|) / q.im ^ 2 * ‖invBranchWord c W 1‖ * ‖c - q‖ ≤
          Kcoord1 * ‖invBranchWord c W 1‖ * ‖c - q‖ := by
        rw [hKc1]
        have hk : ‖q‖ + |q.im| ≤ (2 * ‖q‖ + |q.im|) * |q.im| + ‖q‖ ^ 2 := by
          nlinarith only [hq1, hqyp, Complex.abs_im_le_norm q]
        gcongr
      rw [← hKtrap]
      linarith only [h1, hKc2_wd, h2, htail, (show (Kcoord1 * ‖invBranchWord c W 1‖ + Ktrap) *
        ‖c - q‖ = Kcoord1 * ‖invBranchWord c W 1‖ * ‖c - q‖ + Ktrap * ‖c - q‖ by ring)]
  rcases coord_diff_le hqy hδy 0 0 with ⟨hcy, _, _⟩
  refine ⟨W.length, (isCapturedAtDepth_norm_iff (by omega) c W.length).mpr
    ⟨hclens, hcy, W, rfl, hW_dig, htrap⟩, ?_⟩
  have hWlo : (m : ℝ) - (K0 : ℝ) ≤ (W.length : ℝ) := by
    have : (m : ℝ) ≤ (W.length : ℝ) + (K0 : ℝ) := by
      exact_mod_cast (show m ≤ W.length + K0 by omega)
    linarith only [this]
  have hWhi : (W.length : ℝ) ≤ (P0.length : ℝ) + (m : ℝ) := by
    exact_mod_cast (show W.length ≤ P0.length + m by omega)
  have hr1 : Real.log (R1 / ‖α0‖) / Real.log ‖q‖ ≤ |Real.log (R1 / ‖α0‖)| / Real.log ‖q‖ :=
    div_le_div_of_nonneg_right (le_abs_self _) hlogq.le
  have hr2 : -(|Real.log (R1 / ‖α0‖)| / Real.log ‖q‖) ≤ Real.log (R1 / ‖α0‖) / Real.log ‖q‖ := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_abs_le _) hlogq.le
  exact abs_le.mpr
    ⟨by linarith only [hWlo, hm_ge, hlog_sp, hr2, Nat.cast_nonneg (α := ℝ) P0.length],
     by linarith only [hWhi, hm_lt, hlog_sp, hr1, Nat.cast_nonneg (α := ℝ) K0]⟩

/-- **General Coprime-Bicycle Theorem** (all `n ≥ 2`): let `q ∈ X_n \ ℝ` admit (i) a strict uniform
gap `gap > 0` separating all forward iterates `T_{u, q}(1)` (`u ∈ D_n^*`) from `Q(q)` together with
an escape threshold `L1 ≥ n - 1/2` satisfying `L1 + (n - 1) < (‖q‖^2 - 2 |Re q|) L1`, (ii) a prefix
`P0` to `v = T_{P0, q}(1)` and two coprime-length return cycles `A, B` at `v` with distinct initial
digits and nonzero transverse derivative `α_0 = D_{P0} + D_A / (q^{|A|} - 1) ≠ 0`, and (iii) a
finite list of shift-suffix pairs `(j, s)` of bounded shift covering an annulus `{R1 ≤ ‖ξ‖ ≤ R2}`
(`0 < R1`, `‖q‖ R1 < R2`) into `Q(q)` with strict margin `μ > 0`. Then `q` is an isolated point of
`Upsilon_n` lying in `Upsilon_n ∩ interior(M_n)`, a punctured disk around `q` lies in `Theta_fin(n)`
with logarithmic capture depth `|kappa_n(c) - log(1 / ‖c - q‖) / log ‖q‖| ≤ C`, and `2 q` has
uncountably many addresses in `E(q, 2n - 1)`. -/
theorem coprime_bicycle_isolated_uncaptured_interior (n : ℕ) (hn : 2 ≤ n) (q : ℂ)
    (hqlens : q ∈ canonicalLens n) (hqy : q.im ≠ 0)
    (gap L1 : ℝ) (hgap : 0 < gap) (hL1 : (n : ℝ) - 1 / 2 ≤ L1)
    (hesc : L1 + ((n : ℝ) - 1) < (‖q‖ ^ 2 - 2 * |q.re|) * L1)
    (hsep : ∀ u : List ℤ, (∀ d ∈ u, d ∈ diffDigits n) →
      gap < max (|coordL1 q (invBranchWord q u 1)| - ((n : ℝ) - 1 / 2 - |q.re|) / ‖q‖ ^ 2)
        (|coordL2 q (invBranchWord q u 1)| - ((n : ℝ) - 1 / 2)))
    (P0 A B : List ℤ) (hP0 : ∀ d ∈ P0, d ∈ diffDigits n)
    (hA : ∀ d ∈ A, d ∈ diffDigits n) (hB : ∀ d ∈ B, d ∈ diffDigits n)
    (hAlen : 1 ≤ A.length) (hBlen : 1 ≤ B.length) (hcop : Nat.Coprime A.length B.length)
    (hdiff : A.headD 0 ≠ B.headD 0)
    (hfixA : invBranchWord q A (invBranchWord q P0 1) = invBranchWord q P0 1)
    (hfixB : invBranchWord q B (invBranchWord q P0 1) = invBranchWord q P0 1)
    (hα : invBranchDeriv q P0 0 1 +
      invBranchDeriv q A 0 (invBranchWord q P0 1) / (q ^ A.length - 1) ≠ 0)
    (K0 : ℕ) (R1 R2 μ : ℝ) (hR1 : 0 < R1) (hR2 : ‖q‖ * R1 < R2) (hμ : 0 < μ)
    (cover : List (ℕ × List ℤ))
    (hcov_words : ∀ p ∈ cover, (∀ d ∈ p.2, d ∈ diffDigits n) ∧ p.1 + p.2.length ≤ K0)
    (hcov_ann : ∀ ξ : ℂ, R1 ≤ ‖ξ‖ → ‖ξ‖ ≤ R2 → ∃ p ∈ cover,
      |coordL2 q (invBranchWord q p.2 (invBranchWord q P0 1) +
        q ^ (p.1 + p.2.length) * q⁻¹ ^ K0 * ξ)| < (n : ℝ) - 1 / 2 - μ ∧
      |coordL1 q (invBranchWord q p.2 (invBranchWord q P0 1) +
        q ^ (p.1 + p.2.length) * q⁻¹ ^ K0 * ξ)| <
        ((n : ℝ) - 1 / 2 - |q.re|) / ‖q‖ ^ 2 - μ) :
    q ∈ uncapturedSet n ∩ interior (connectednessLocus n) ∧
    ¬ Set.Countable {t : ℕ → ℤ | (∀ k : ℕ, t k ∈ collinearDigits (2 * n - 1)) ∧
      HasSum (fun k : ℕ => (t k : ℂ) * q⁻¹ ^ k) (2 * q)} ∧
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      Metric.ball q ρ ∩ uncapturedSet n = {q} ∧
      ∀ c : ℂ, 0 < ‖c - q‖ → ‖c - q‖ < ρ →
        c ∈ capturedSet n ∧
        |(captureDepth n c : ℝ) - Real.log (1 / ‖c - q‖) / Real.log ‖q‖| ≤ C := by
  have hn1 : 1 ≤ n := by omega
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq1 : 1 < ‖q‖ := hqlens.1
  have hqpos : 0 < ‖q‖ := zero_lt_one.trans hq1
  have hlogq : 0 < Real.log ‖q‖ := Real.log_pos hq1
  have hqyp : 0 < |q.im| := abs_pos.mpr hqy
  have hR2p : 0 < R2 := (mul_pos hqpos hR1).trans hR2
  have hunc := bicycle_addresses_uncountable hq1 hn P0 A B hP0 hA hB hAlen hBlen hdiff hfixA hfixB
  have hqM : q ∈ connectednessLocus n := by
    have hne : ({t : ℕ → ℤ | (∀ k : ℕ, t k ∈ collinearDigits (2 * n - 1)) ∧
        HasSum (fun k : ℕ => (t k : ℂ) * q⁻¹ ^ k) (2 * q)}).Nonempty := by
      by_contra he
      exact hunc (by rw [Set.not_nonempty_iff_eq_empty.mp he]; exact Set.countable_empty)
    exact ⟨hq1, connected_of_markedPoint hq1 hn hne⟩
  have hq_ups : q ∈ uncapturedSet n := ⟨⟨hqM, hqlens⟩, fun h => h.elim
    (fun ⟨k, hk⟩ => by
      rcases (isCapturedAtDepth_norm_iff hn1 q k).mp hk with ⟨_, _, u, _, hu, hw⟩
      rcases lt_max_iff.mp (hsep u hu) with h1 | h2 <;> [linarith only [h1, hw.2, hgap];
        linarith only [h2, hw.1, hgap]])
    (fun hr => hqy ((mem_range_ofReal_iff q).mp hr))⟩
  set v : ℂ := invBranchWord q P0 1
  set cA : ℂ := invBranchDeriv q A 0 v / (q ^ A.length - 1)
  set cB : ℂ := invBranchDeriv q B 0 v / (q ^ B.length - 1)
  set α0 : ℂ := invBranchDeriv q P0 0 1 + cA
  have hαp : 0 < ‖α0‖ := norm_pos_iff.mpr hα
  obtain ⟨Borb, hBd⟩ : ∃ b : ℝ, b = (1 + ‖v‖ + ((n : ℝ) - 1) / (‖q‖ - 1)) *
      ‖q‖ ^ (P0.length + A.length + B.length + K0) := ⟨_, rfl⟩
  have hKnn : 0 ≤ ((n : ℝ) - 1) / (‖q‖ - 1) :=
    div_nonneg (by linarith only [hn2r]) (sub_pos.mpr hq1).le
  have hB1 : 1 ≤ Borb := hBd ▸ one_le_mul_of_one_le_of_one_le
    (by linarith only [norm_nonneg v, hKnn]) (one_le_pow₀ hq1.le)
  have hBge : ((n : ℝ) - 1) / (‖q‖ - 1) * ‖q‖ ≤ Borb := hBd ▸ mul_le_mul
    (by linarith only [norm_nonneg v])
    (by simpa only [pow_one] using pow_le_pow_right₀ hq1.le (show 1 ≤ _ by omega))
    hqpos.le (by linarith only [norm_nonneg v, hKnn])
  obtain ⟨Clin, hCd⟩ : ∃ x : ℝ, x = ‖q‖ ^ K0 * (‖q‖ ^ (A.length * B.length) * ‖cB - cA‖ + ‖cB‖) +
      (K0 : ℝ) * Borb * ‖q‖ ^ K0 := ⟨_, rfl⟩
  have hCp : 0 ≤ Clin := by rw [hCd]; positivity
  obtain ⟨Bw, hBwd⟩ : ∃ x : ℝ, x = 2 * (L1 + (n : ℝ)) * (‖q‖ + 1) := ⟨_, rfl⟩
  have hBwp : 0 < Bw := by
    have : 0 < L1 := by linarith only [hL1, hn2r]
    rw [hBwd]; positivity
  obtain ⟨Kc1, hKc1⟩ : ∃ x : ℝ, x = 2 * ((2 * ‖q‖ + |q.im|) * |q.im| + ‖q‖ ^ 2) / q.im ^ 2 :=
    ⟨_, rfl⟩
  have hKc1p : 0 < Kc1 := by rw [hKc1]; positivity
  obtain ⟨Kc2, hKc2⟩ : ∃ x : ℝ, x = ‖q‖ ^ 2 / |q.im| := ⟨_, rfl⟩
  have hKc2p : 0 < Kc2 := by rw [hKc2]; positivity
  obtain ⟨Ktr, hKtr⟩ : ∃ x : ℝ, x = 8 * (n : ℝ) * ‖q‖ := ⟨_, rfl⟩
  have hKtrp : 0 < Ktr := by rw [hKtr]; positivity
  obtain ⟨Kzb, hKzb⟩ : ∃ x : ℝ, x = Borb + ‖q‖ ^ K0 * R2 + 1 := ⟨_, rfl⟩
  have hKzbp : 0 < Kzb := by rw [hKzb]; positivity
  obtain ⟨N0, hN0⟩ : ∃ x : ℝ, x = (P0.length + K0 + 1 : ℝ) +
      max 0 (Real.log (R2 / ‖α0‖) / Real.log ‖q‖) := ⟨_, rfl⟩
  have hN0p : 0 < N0 := by rw [hN0]; positivity
  obtain ⟨Kq, hKq⟩ : ∃ x : ℝ, x = 2 * Borb * (‖q‖ ^ (P0.length + K0 + 1) * (R2 / ‖α0‖)) *
      (2 * N0 ^ 2 + 8 / (Real.log ‖q‖) ^ 2) := ⟨_, rfl⟩
  have hKqp : 0 < Kq := by rw [hKq]; positivity
  rcases Metric.isOpen_iff.mp ((isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_id.add continuous_const)) continuous_const)))
    q hqlens with ⟨ρl, hρl, hbl⟩
  rcases Metric.isOpen_iff.mp (isOpen_lt continuous_const
    ((((continuous_pow 2).comp continuous_norm).sub
      (continuous_const.mul (continuous_abs.comp Complex.continuous_re))).mul continuous_const))
    q hesc with ⟨ρe, hρe, hbe⟩
  obtain ⟨ρ, hρp, hρl', hρe', hρy, hρ4, hρlg, hρgp, hρli, hρtl, hρqd, hρw⟩ :
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρl ∧ ρ ≤ ρe ∧ ρ ≤ |q.im| / 2 ∧ ρ ≤ 1 / 4 ∧
        ρ ≤ R1 / (‖α0‖ * ‖q‖ ^ (A.length * B.length + K0)) ∧
        ρ ≤ (gap / 2) / (Kc1 * Bw + Ktr + 1) ∧ ρ ≤ (μ / 4) / (Kc2 * Clin + 1) ∧
        ρ ≤ (μ / 4) / (Kc1 * Kzb + Ktr + 1) ∧ ρ ≤ ((μ / 4) / (Kc2 * Kq + 1)) ^ 2 ∧
        ρ ≤ (Real.log 2 / (N0 + 2 / Real.log ‖q‖ + 1)) ^ 2 := by
    let a1 := min (min ρl ρe) (min (|q.im| / 2) (1 / 4))
    let a2 := min (R1 / (‖α0‖ * ‖q‖ ^ (A.length * B.length + K0)))
      (min ((gap / 2) / (Kc1 * Bw + Ktr + 1)) ((μ / 4) / (Kc2 * Clin + 1)))
    let a3 := min ((μ / 4) / (Kc1 * Kzb + Ktr + 1))
      (min (((μ / 4) / (Kc2 * Kq + 1)) ^ 2) ((Real.log 2 / (N0 + 2 / Real.log ‖q‖ + 1)) ^ 2))
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have ha1 : 0 < a1 := lt_min (lt_min hρl hρe) (lt_min (half_pos hqyp) (by norm_num))
    have ha2 : 0 < a2 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have ha3 : 0 < a3 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    exact ⟨min a1 (min a2 a3), lt_min ha1 (lt_min ha2 ha3),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hcap : ∀ c : ℂ, 0 < ‖c - q‖ → ‖c - q‖ < ρ →
      ∃ k : ℕ, IsCapturedAtDepth n c k ∧
        |(k : ℝ) - Real.log (1 / ‖c - q‖) / Real.log ‖q‖| ≤
          |Real.log (R1 / ‖α0‖)| / Real.log ‖q‖ + (P0.length + K0 + 2 : ℝ) := by
    intro c hδ0 hδ
    have hcl : c ∈ canonicalLens n :=
      hbl (by simpa [Metric.mem_ball, dist_eq_norm] using hδ.trans_le hρl')
    refine bicycle_punctured_point hn hcl hq1 hqy hP0 hA hB hAlen hBlen hcop hfixA hfixB hα
      hR1 hR2 hμ hcov_words hcov_ann hB1 hBge
      (fun a b s hs hsl p r hpr => hBd ▸ bicycle_prefix_orbit_le hn hq1 hP0 hA hB
        hfixA hfixB K0 a b hs hsl p r hpr)
      hCd.symm.le hKc1 hKc2 hKtr hKzb.symm.le hN0.symm.le hKq.symm.le hδ0
      (by linarith only [hδ, hρ4]) (hδ.le.trans hρy) (hδ.le.trans hρ4) ?_ ?_ ?_ ?_ ?_
    · have h1 := (lt_div_iff₀ (mul_pos hαp (pow_pos hqpos _))).mp (hδ.trans_le hρlg)
      linarith only [h1, (show ‖c - q‖ * (‖α0‖ * ‖q‖ ^ (A.length * B.length + K0)) =
        ‖q‖ ^ (A.length * B.length + K0) * (‖α0‖ * ‖c - q‖) by ring)]
    · have h1 := (lt_div_iff₀ (by positivity : 0 < Kc2 * Clin + 1)).mp (hδ.trans_le hρli)
      nlinarith only [h1, hδ0]
    · have hs : Real.sqrt ‖c - q‖ < (μ / 4) / (Kc2 * Kq + 1) := by
        simpa only [Real.sqrt_sq (by positivity : 0 ≤ (μ / 4) / (Kc2 * Kq + 1))] using
          Real.sqrt_lt_sqrt hδ0.le (hδ.trans_le hρqd)
      have h1 := (lt_div_iff₀ (by positivity : 0 < Kc2 * Kq + 1)).mp hs
      nlinarith only [h1, Real.sqrt_pos.mpr hδ0]
    · have h1 := (lt_div_iff₀ (by positivity : 0 < Kc1 * Kzb + Ktr + 1)).mp (hδ.trans_le hρtl)
      nlinarith only [h1, hδ0]
    · have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      simpa only [Real.sqrt_sq (by positivity : 0 ≤ Real.log 2 / (N0 + 2 / Real.log ‖q‖ + 1))]
        using Real.sqrt_le_sqrt (hδ.le.trans hρw)
  have hball_M : Metric.ball q ρ ⊆ connectednessLocus n := fun c hc => by
    by_cases hcq : c = q
    · rwa [hcq]
    · rcases hcap c (norm_pos_iff.mpr (sub_ne_zero.mpr hcq))
        (by simpa [Metric.mem_ball, dist_eq_norm] using hc) with ⟨k, hk, _⟩
      exact interior_subset
        ((canonicalLens_eq_and_capturedSet_open_subset_interior n hn).2.2.2.2 ⟨k, hk⟩).1
  obtain ⟨cs, hcsd⟩ : ∃ x : ℝ, x = (gap / 2) * (|q.im| / ‖q‖ ^ 2) * ((‖q‖ - 1) / Bw) := ⟨_, rfl⟩
  have hcsp : 0 < cs := by rw [hcsd]; have := sub_pos.mpr hq1; positivity
  set C : ℝ := max (|Real.log (R1 / ‖α0‖)| / Real.log ‖q‖ + (P0.length + K0 + 2 : ℝ))
    (|Real.log cs| / Real.log ‖q‖ + 1)
  refine ⟨⟨hq_ups, mem_interior.mpr ⟨Metric.ball q ρ, hball_M, Metric.isOpen_ball,
    Metric.mem_ball_self hρp⟩⟩, hunc, ρ, C, hρp,
    le_trans (by positivity) (le_max_right _ _), ?_, ?_⟩
  · ext c; simp only [Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, Set.mem_singleton_iff]
    refine ⟨fun ⟨hδ, hcu⟩ => ?_, fun h => by subst h; simpa using ⟨hρp, hq_ups⟩⟩
    by_contra hne
    rcases hcap c (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hδ with ⟨k, hk, _⟩
    exact hcu.2 (Or.inl ⟨k, hk⟩)
  · intro c hδ0 hδ
    rcases hcap c hδ0 hδ with ⟨k, hk, hk_bd⟩
    refine ⟨⟨k, hk⟩, ?_⟩
    have hmem : IsCapturedAtDepth n c (captureDepth n c) :=
      Nat.sInf_mem (show {j : ℕ | IsCapturedAtDepth n c j}.Nonempty from ⟨k, hk⟩)
    rcases (isCapturedAtDepth_norm_iff hn1 c (captureDepth n c)).mp hmem with
      ⟨hclens, _, u, hulen, hu, hucap⟩
    have hcinv : L1 + ((n : ℝ) - 1) ≤ (‖c‖ ^ 2 - 2 * |c.re|) * L1 :=
      (hbe (by simpa [Metric.mem_ball, dist_eq_norm] using hδ.trans_le hρe')).le
    have herr : Kc1 * Bw * ‖c - q‖ + Ktr * ‖c - q‖ ≤ gap / 2 := by
      have h1 := (lt_div_iff₀ (by positivity : 0 < Kc1 * Bw + Ktr + 1)).mp (hδ.trans_le hρgp)
      nlinarith only [h1, hδ0]
    have hlow := capture_depth_lower_of_gap hn hqlens hqy hL1 hsep (hδ.le.trans hρy)
      (hδ.le.trans hρ4) hclens hcinv hBwp
      (fun w hw1 hw2 => hBwd ▸ trap_box_norm_le hn hq1 hqy hclens.1 (hδ.le.trans hρy)
        (hδ.le.trans hρ4) hL1 hw1 hw2) (by rwa [hKc1, hKtr] at herr) hu hucap
    rw [hulen, ← hcsd] at hlow
    have hdn := log_depth_lower_of_exp hq1 hδ0 hcsp hlow
    have hck : (captureDepth n c : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sInf_le hk
    have hCl : |Real.log (R1 / ‖α0‖)| / Real.log ‖q‖ + (P0.length + K0 + 2 : ℝ) ≤ C :=
      le_max_left _ _
    have hCr : |Real.log cs| / Real.log ‖q‖ + 1 ≤ C := le_max_right _ _
    exact abs_le.mpr ⟨by linarith only [hdn, hCr],
      by linarith only [hck, (abs_le.mp hk_bd).2, hCl]⟩

/-! ### Section 3: The Irreducible Sextic `X^6 + 2 X^4 + X^3 + X^2 + 2` and Its Six Roots -/

private theorem poly_exists_root_in_ball (P : Polynomial ℂ) (z0 : ℂ) {r : ℝ} (hr : 0 < r)
    (hsphere : ∀ z : ℂ, ‖z - z0‖ = r → ‖P.eval z0‖ < ‖P.eval z‖) :
    ∃ w : ℂ, ‖w - z0‖ < r ∧ P.eval w = 0 := by
  have hcomp : IsCompact (Metric.closedBall z0 r) := isCompact_closedBall z0 r
  have hne : (Metric.closedBall z0 r).Nonempty := Metric.nonempty_closedBall.mpr hr.le
  have hcont : Continuous (fun z : ℂ => ‖P.eval z‖) := continuous_norm.comp P.continuous
  obtain ⟨w, hw_mem, hw_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hw_le : ‖w - z0‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw_mem
  have hw_lt : ‖w - z0‖ < r := lt_of_le_of_ne hw_le (fun heq => by
    have h1 : ‖P.eval w‖ ≤ ‖P.eval z0‖ :=
      hw_min (Metric.mem_closedBall_self hr.le)
    linarith only [h1, hsphere w heq])
  refine ⟨w, hw_lt, ?_⟩
  by_contra hPw
  let Q : Polynomial ℂ := P.comp (Polynomial.X + Polynomial.C w)
  have hQ_eval : ∀ h : ℂ, Q.eval h = P.eval (w + h) := fun h => by
    simp [Q, Polynomial.eval_comp, add_comm]
  have hQ0 : Q.coeff 0 = P.eval w := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hQ_eval, add_zero]
  have hex_k : ∃ k : ℕ, 1 ≤ k ∧ Q.coeff k ≠ 0 := by
    by_contra hall
    have hconst : Q = Polynomial.C (Q.coeff 0) := by
      ext k
      cases k with
      | zero => simp
      | succ k =>
          simp only [Polynomial.coeff_C_succ]
          exact not_ne_iff.mp (fun hne' => hall ⟨k + 1, Nat.succ_pos k, hne'⟩)
    have hsp := hsphere (z0 + (r : ℂ)) (by
      simp [Complex.norm_real, abs_of_pos hr])
    have he1 : P.eval z0 = P.eval w := by
      have := hQ_eval (z0 - w)
      rw [add_sub_cancel, hconst, Polynomial.eval_C, hQ0] at this
      exact this.symm
    have he2 : P.eval (z0 + (r : ℂ)) = P.eval w := by
      have := hQ_eval (z0 + (r : ℂ) - w)
      rw [add_sub_cancel, hconst, Polynomial.eval_C, hQ0] at this
      exact this.symm
    rw [he1, he2] at hsp
    exact lt_irrefl _ hsp
  let m : ℕ := Nat.find hex_k
  obtain ⟨hm1, hQm⟩ := Nat.find_spec hex_k
  have hQ_low : ∀ k : ℕ, 1 ≤ k → k < m → Q.coeff k = 0 := fun k hk1 hkm =>
    not_ne_iff.mp (fun hne' => Nat.find_min hex_k hkm ⟨hk1, hne'⟩)
  let S : Polynomial ℂ := Polynomial.X ^ m + Polynomial.C (P.eval w / Q.coeff m)
  have hSdeg : S.degree ≠ 0 := by
    have : S.degree = (m : WithBot ℕ) :=
      Polynomial.degree_X_pow_add_C (by omega) _
    rw [this]
    exact_mod_cast (show m ≠ 0 by omega)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root S hSdeg
  have hum : Q.coeff m * u ^ m = -P.eval w := by
    have h1 : u ^ m + P.eval w / Q.coeff m = 0 := by
      simpa [S, Polynomial.IsRoot] using hu
    have h2 : u ^ m = -(P.eval w / Q.coeff m) := eq_neg_of_add_eq_zero_left h1
    rw [h2, mul_neg, mul_div_cancel₀ _ hQm]
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : m ≠ 0), mul_zero] at hum
    exact hPw (neg_eq_zero.mp hum.symm)
  let tail : Finset ℕ := (Finset.range (Q.natDegree + 1)).filter (fun k => m < k)
  let Ctail : ℝ := ∑ k ∈ tail, ‖Q.coeff k‖ * ‖u‖ ^ k
  have hQ_exp : ∀ t : ℝ, 0 < t → t < 1 →
      ‖P.eval (w + (t : ℂ) * u)‖ ≤ (1 - t ^ m) * ‖P.eval w‖ + Ctail * t ^ (m + 1) := by
    intro t ht0 ht1
    have hsplit : P.eval (w + (t : ℂ) * u) =
        ((1 - t ^ m : ℝ) : ℂ) * P.eval w +
          ∑ k ∈ tail, Q.coeff k * ((t : ℂ) * u) ^ k := by
      rw [← hQ_eval, Polynomial.eval_eq_sum_range]
      have hm_le : m ≤ Q.natDegree := Polynomial.le_natDegree_of_ne_zero hQm
      have h0_mem : 0 ∈ Finset.range (Q.natDegree + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0_mem, pow_zero, mul_one, hQ0]
      have hm_mem : m ∈ (Finset.range (Q.natDegree + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ hm_mem, mul_pow, ← mul_assoc, mul_comm (Q.coeff m),
        mul_assoc, hum]
      have hrest : (∑ x ∈ ((Finset.range (Q.natDegree + 1)).erase 0).erase m,
            Q.coeff x * ((t : ℂ) * u) ^ x) =
          ∑ k ∈ tail, Q.coeff k * ((t : ℂ) * u) ^ k := by
        symm
        refine Finset.sum_subset (fun k hk => ?_) (fun k hk hnk => ?_)
        · rcases Finset.mem_filter.mp hk with ⟨hr', hmk⟩
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hr'⟩⟩
        · rcases Finset.mem_erase.mp hk with ⟨hkm, hk0⟩
          rcases Finset.mem_erase.mp hk0 with ⟨hkz, hkr⟩
          have hlt : k < m := by
            by_contra hge
            exact hnk (Finset.mem_filter.mpr ⟨hkr, by omega⟩)
          rw [hQ_low k (by omega) hlt, zero_mul]
      rw [hrest]
      push_cast
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg _)
      rw [Complex.norm_real, Real.norm_of_nonneg
        (sub_pos.mpr (pow_lt_one₀ ht0.le ht1 (by omega : m ≠ 0))).le]
    · refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hmk : m + 1 ≤ k := (Finset.mem_filter.mp hk).2
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le,
        mul_pow, show ‖Q.coeff k‖ * (t ^ k * ‖u‖ ^ k) = ‖Q.coeff k‖ * ‖u‖ ^ k * t ^ k by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht0.le ht1.le hmk) (by positivity)
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hPw_pos : 0 < ‖P.eval w‖ := norm_pos_iff.mpr hPw
  let t : ℝ := min (1 / 2) (min ((r - ‖w - z0‖) / (2 * ‖u‖)) (‖P.eval w‖ / (2 * (Ctail + 1))))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min
    (div_pos (sub_pos.mpr hw_lt) (mul_pos two_pos hupos))
    (div_pos hPw_pos (mul_pos two_pos (by
      have : 0 ≤ Ctail := Finset.sum_nonneg (fun _ _ => by positivity)
      linarith only [this]))))
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hw_ball : w + (t : ℂ) * u ∈ Metric.closedBall z0 r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : ‖w + (t : ℂ) * u - z0‖ ≤ ‖w - z0‖ + t * ‖u‖ := by
      have : w + (t : ℂ) * u - z0 = (w - z0) + (t : ℂ) * u := by ring
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have h2 : t ≤ (r - ‖w - z0‖) / (2 * ‖u‖) := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : t * ‖u‖ ≤ (r - ‖w - z0‖) / 2 := by
      have := mul_le_mul_of_nonneg_right h2 hupos.le
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hupos.ne'] at this
    linarith only [h1, h3, hw_lt]
  have hval := hQ_exp t ht_pos ht1
  have hCt : Ctail * t < ‖P.eval w‖ := by
    have hCnn : 0 ≤ Ctail := Finset.sum_nonneg (fun _ _ => by positivity)
    have h2 : t ≤ ‖P.eval w‖ / (2 * (Ctail + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h3 := (le_div_iff₀ (by linarith only [hCnn] : 0 < 2 * (Ctail + 1))).mp h2
    nlinarith only [h3, hCnn, ht_pos, hPw_pos]
  have hstrict : ‖P.eval (w + (t : ℂ) * u)‖ < ‖P.eval w‖ := by
    have htm : 0 < t ^ m := pow_pos ht_pos m
    have : Ctail * t ^ (m + 1) < t ^ m * ‖P.eval w‖ := by
      rw [pow_succ, ← mul_assoc, mul_comm Ctail, mul_assoc]
      exact mul_lt_mul_of_pos_left hCt htm
    linarith only [hval, this]
  exact not_le_of_gt hstrict (hw_min hw_ball)

private noncomputable def fC : Polynomial ℂ :=
  Polynomial.X ^ 6 + 2 * Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2

private theorem aeval_witnessPoly (z : ℂ) :
    Polynomial.aeval z witnessPoly = z ^ 6 + 2 * z ^ 4 + z ^ 3 + z ^ 2 + 2 := by
  simp only [witnessPoly, map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]

private theorem eval_fC (z : ℂ) :
    fC.eval z = z ^ 6 + 2 * z ^ 4 + z ^ 3 + z ^ 2 + 2 := by
  simp [fC]

private theorem witnessPoly_map_C : witnessPoly.map (Int.castRingHom ℂ) = fC := by
  simp [witnessPoly, fC]

private theorem fC_taylor_rem (z0 h : ℂ) (hz0 : ‖z0‖ ≤ 3 / 2) (hh : ‖h‖ ≤ 1) :
    ‖fC.eval (z0 + h) - fC.eval z0 -
      (6 * z0 ^ 5 + 8 * z0 ^ 3 + 3 * z0 ^ 2 + 2 * z0) * h‖ ≤ 236 * ‖h‖ ^ 2 := by
  have hid : fC.eval (z0 + h) - fC.eval z0 -
      (6 * z0 ^ 5 + 8 * z0 ^ 3 + 3 * z0 ^ 2 + 2 * z0) * h =
      ((15 * z0 ^ 4 + 12 * z0 ^ 2 + 3 * z0 + 1) +
        (20 * z0 ^ 3 + 8 * z0 + 1) * h +
        (15 * z0 ^ 2 + 2) * h ^ 2 + 6 * z0 * h ^ 3 + h ^ 4) * h ^ 2 := by
    simp only [eval_fC]
    ring
  rw [hid, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hz2 : ‖z0‖ ^ 2 ≤ 9 / 4 := by nlinarith only [hz0, norm_nonneg z0]
  have hz3 : ‖z0‖ ^ 3 ≤ 27 / 8 := by nlinarith only [hz0, hz2, norm_nonneg z0]
  have hz4 : ‖z0‖ ^ 4 ≤ 81 / 16 := by nlinarith only [hz2]
  have hh2 : ‖h‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg h) hh
  have hh3 : ‖h‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg h) hh
  have hh4 : ‖h‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg h) hh
  have hc2 : ‖15 * z0 ^ 4 + 12 * z0 ^ 2 + 3 * z0 + 1‖ ≤ 109 := by
    have t1 := norm_add_le (15 * z0 ^ 4 + 12 * z0 ^ 2 + 3 * z0) (1 : ℂ)
    have t2 := norm_add_le (15 * z0 ^ 4 + 12 * z0 ^ 2) (3 * z0)
    have t3 := norm_add_le (15 * z0 ^ 4) (12 * z0 ^ 2)
    simp only [norm_mul, norm_pow, norm_one, Complex.norm_ofNat] at t1 t2 t3
    linarith only [t1, t2, t3, hz0, hz2, hz4]
  have hc3 : ‖(20 * z0 ^ 3 + 8 * z0 + 1) * h‖ ≤ 81 := by
    rw [norm_mul]
    have t1 := norm_add_le (20 * z0 ^ 3 + 8 * z0) (1 : ℂ)
    have t2 := norm_add_le (20 * z0 ^ 3) (8 * z0)
    simp only [norm_mul, norm_pow, norm_one, Complex.norm_ofNat] at t1 t2
    nlinarith only [t1, t2, hz0, hz3, hh, norm_nonneg (20 * z0 ^ 3 + 8 * z0 + 1)]
  have hc4 : ‖(15 * z0 ^ 2 + 2) * h ^ 2‖ ≤ 36 := by
    rw [norm_mul, norm_pow]
    have t1 := norm_add_le (15 * z0 ^ 2) (2 : ℂ)
    simp only [norm_mul, norm_pow, Complex.norm_ofNat] at t1
    nlinarith only [t1, hz2, hh2, norm_nonneg (15 * z0 ^ 2 + 2)]
  have hc5 : ‖6 * z0 * h ^ 3‖ ≤ 9 := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    nlinarith only [hz0, hh3, norm_nonneg z0]
  have hc6 : ‖h ^ 4‖ ≤ 1 := by rwa [norm_pow]
  have s1 := norm_add_le ((15 * z0 ^ 4 + 12 * z0 ^ 2 + 3 * z0 + 1) +
    (20 * z0 ^ 3 + 8 * z0 + 1) * h + (15 * z0 ^ 2 + 2) * h ^ 2 + 6 * z0 * h ^ 3) (h ^ 4)
  have s2 := norm_add_le ((15 * z0 ^ 4 + 12 * z0 ^ 2 + 3 * z0 + 1) +
    (20 * z0 ^ 3 + 8 * z0 + 1) * h + (15 * z0 ^ 2 + 2) * h ^ 2) (6 * z0 * h ^ 3)
  have s3 := norm_add_le ((15 * z0 ^ 4 + 12 * z0 ^ 2 + 3 * z0 + 1) +
    (20 * z0 ^ 3 + 8 * z0 + 1) * h) ((15 * z0 ^ 2 + 2) * h ^ 2)
  have s4 := norm_add_le (15 * z0 ^ 4 + 12 * z0 ^ 2 + 3 * z0 + 1)
    ((20 * z0 ^ 3 + 8 * z0 + 1) * h)
  linarith only [s1, s2, s3, s4, hc2, hc3, hc4, hc5, hc6]

private theorem fC_root_near (xr xi Md : ℝ)
    (hz0 : xr ^ 2 + xi ^ 2 ≤ (3 / 2 : ℝ) ^ 2)
    (hf : Complex.normSq (fC.eval ⟨xr, xi⟩) < (1 / 200000 : ℝ) ^ 2)
    (hdf : Md ^ 2 < Complex.normSq
      (6 * (⟨xr, xi⟩ : ℂ) ^ 5 + 8 * (⟨xr, xi⟩ : ℂ) ^ 3 +
        3 * (⟨xr, xi⟩ : ℂ) ^ 2 + 2 * (⟨xr, xi⟩ : ℂ)))
    (hdom : 2 * (1 / 200000 : ℝ) + 236 * (2 / 1000000 : ℝ) ^ 2 < Md * (2 / 1000000 : ℝ)) :
    ∃ w : ℂ, ‖w - ⟨xr, xi⟩‖ < 2 / 1000000 ∧ Polynomial.aeval w witnessPoly = 0 := by
  let z0 : ℂ := ⟨xr, xi⟩
  have hz0_n : ‖z0‖ ≤ 3 / 2 := by
    have h1 : ‖z0‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith only [hz0]
    nlinarith only [h1, norm_nonneg z0]
  have hf_n : ‖fC.eval z0‖ < 1 / 200000 := by
    rw [← Complex.sq_norm] at hf
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hf
  set d0 : ℂ := 6 * z0 ^ 5 + 8 * z0 ^ 3 + 3 * z0 ^ 2 + 2 * z0
  have hdf_n : Md < ‖d0‖ := by
    rw [← Complex.sq_norm] at hdf
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hdf
  obtain ⟨w, hw, hfw⟩ := poly_exists_root_in_ball fC z0 (by norm_num : (0 : ℝ) < 2 / 1000000)
    (fun z hz => by
      set h : ℂ := z - z0
      have hz_eq : z = z0 + h := by simp [h]
      rw [hz_eq]
      have hrem := fC_taylor_rem z0 h hz0_n (by linarith only [hz])
      have h1 : ‖d0 * h‖ - ‖fC.eval z0‖ - ‖fC.eval (z0 + h) - fC.eval z0 - d0 * h‖ ≤
          ‖fC.eval (z0 + h)‖ := by
        have ht1 := norm_add_le (fC.eval (z0 + h))
          (-(fC.eval (z0 + h) - fC.eval z0 - d0 * h) - fC.eval z0)
        have hid : fC.eval (z0 + h) +
            (-(fC.eval (z0 + h) - fC.eval z0 - d0 * h) - fC.eval z0) = d0 * h := by ring
        rw [hid] at ht1
        have ht2 := norm_sub_le (-(fC.eval (z0 + h) - fC.eval z0 - d0 * h)) (fC.eval z0)
        rw [norm_neg] at ht2
        linarith only [ht1, ht2]
      rw [norm_mul, hz] at h1
      have h2 : Md * (2 / 1000000 : ℝ) < ‖d0‖ * (2 / 1000000 : ℝ) :=
        mul_lt_mul_of_pos_right hdf_n (by norm_num)
      have hsqeq : (2 / 1000000 : ℝ) ^ 2 = 4 / 1000000000000 := by norm_num
      rw [hz, hsqeq] at hrem; rw [hsqeq] at hdom
      linarith only [h1, h2, hf_n, hrem, hdom])
  refine ⟨w, hw, ?_⟩
  rwa [aeval_witnessPoly, ← eval_fC]

private theorem three_upper_roots :
    (∃ q : ℂ, ‖q - ⟨200216 / 1000000, 1436157 / 1000000⟩‖ < 2 / 1000000 ∧
      Polynomial.aeval q witnessPoly = 0) ∧
    (∃ r1 : ℂ, ‖r1 - ⟨-796313 / 1000000, 647852 / 1000000⟩‖ < 2 / 1000000 ∧
      Polynomial.aeval r1 witnessPoly = 0) ∧
    (∃ r2 : ℂ, ‖r2 - ⟨596097 / 1000000, 739779 / 1000000⟩‖ < 2 / 1000000 ∧
      Polynomial.aeval r2 witnessPoly = 0) := by
  have hfe : ∀ a b : ℝ, Complex.normSq (fC.eval ⟨a, b⟩) =
      let r := a ^ 2 - b ^ 2; let s := 2 * a * b
      let r2 := r ^ 2 - s ^ 2; let s2 := 2 * r * s
      (r * r2 - s * s2 + 2 * r2 + a * r - b * s + r + 2) ^ 2 +
      (r * s2 + s * r2 + 2 * s2 + a * s + b * r + s) ^ 2 := fun a b => by
    simp only [eval_fC, Complex.normSq_apply, pow_succ, pow_zero, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.re_ofNat,
      Complex.im_ofNat]; ring
  have hde : ∀ a b : ℝ, Complex.normSq
      (6 * (⟨a, b⟩ : ℂ) ^ 5 + 8 * (⟨a, b⟩ : ℂ) ^ 3 +
        3 * (⟨a, b⟩ : ℂ) ^ 2 + 2 * (⟨a, b⟩ : ℂ)) =
      let r := a ^ 2 - b ^ 2; let s := 2 * a * b
      let r3 := a * r - b * s; let s3 := a * s + b * r
      (6 * (r * r3 - s * s3) + 8 * r3 + 3 * r + 2 * a) ^ 2 +
      (6 * (r * s3 + s * r3) + 8 * s3 + 3 * s + 2 * b) ^ 2 := fun a b => by
    simp only [Complex.normSq_apply, pow_succ, pow_zero, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.re_ofNat,
      Complex.im_ofNat]; ring
  refine ⟨fC_root_near (200216 / 1000000) (1436157 / 1000000) 14 (by norm_num)
      (by rw [hfe]; norm_num) (by rw [hde]; norm_num) (by norm_num),
    fC_root_near (-796313 / 1000000) (647852 / 1000000) 10 (by norm_num)
      (by rw [hfe]; norm_num) (by rw [hde]; norm_num) (by norm_num),
    fC_root_near (596097 / 1000000) (739779 / 1000000) 7 (by norm_num)
      (by rw [hfe]; norm_num) (by rw [hde]; norm_num) (by norm_num)⟩

private theorem aeval_witnessPoly_conj {z : ℂ} (hz : Polynomial.aeval z witnessPoly = 0) :
    Polynomial.aeval (starRingEnd ℂ z) witnessPoly = 0 := by
  have h := congrArg (starRingEnd ℂ) hz
  simpa only [aeval_witnessPoly, map_add, map_mul, map_pow, map_ofNat, map_zero] using h

private theorem coord_box_of_ball {z : ℂ} {xr xi r : ℝ} (h : ‖z - ⟨xr, xi⟩‖ < r) :
    xr - r < z.re ∧ z.re < xr + r ∧ xi - r < z.im ∧ z.im < xi + r := by
  have hr : |z.re - xr| < r := lt_of_le_of_lt (Complex.abs_re_le_norm (z - ⟨xr, xi⟩)) h
  have hi : |z.im - xi| < r := lt_of_le_of_lt (Complex.abs_im_le_norm (z - ⟨xr, xi⟩)) h
  rw [abs_lt] at hr hi
  exact ⟨by linarith only [hr.1], by linarith only [hr.2],
    by linarith only [hi.1], by linarith only [hi.2]⟩

private theorem witnessPoly_monic_and_deg :
    witnessPoly.Monic ∧ witnessPoly.natDegree = 6 ∧ witnessPoly.coeff 0 = 2 := by
  have hdeg : witnessPoly.natDegree = 6 := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · unfold witnessPoly
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_X_pow_le (2 : ℤ) 4).trans (by norm_num)
    · simp [witnessPoly, Polynomial.coeff_X_pow]
  refine ⟨?_, hdeg, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp [witnessPoly, Polynomial.coeff_X_pow]
  · simp [witnessPoly]

private theorem fC_monic_and_deg : fC.Monic ∧ fC.natDegree = 6 := by
  rw [← witnessPoly_map_C]
  exact ⟨witnessPoly_monic_and_deg.1.map _,
    (witnessPoly_monic_and_deg.1.natDegree_map _).trans witnessPoly_monic_and_deg.2.1⟩

private theorem witnessPoly_six_roots_eq {q r1 r2 : ℂ}
    (hq : ‖q - ⟨200216 / 1000000, 1436157 / 1000000⟩‖ < 2 / 1000000)
    (hq0 : Polynomial.aeval q witnessPoly = 0)
    (hr1 : ‖r1 - ⟨-796313 / 1000000, 647852 / 1000000⟩‖ < 2 / 1000000)
    (hr10 : Polynomial.aeval r1 witnessPoly = 0)
    (hr2 : ‖r2 - ⟨596097 / 1000000, 739779 / 1000000⟩‖ < 2 / 1000000)
    (hr20 : Polynomial.aeval r2 witnessPoly = 0) :
    let S : Finset ℂ := {q, starRingEnd ℂ q, r1, starRingEnd ℂ r1, r2, starRingEnd ℂ r2}
    S.card = 6 ∧
    (∀ z : ℂ, Polynomial.aeval z witnessPoly = 0 ↔ z ∈ S) ∧
    fC = ∏ z ∈ S, (Polynomial.X - Polynomial.C z) := by
  intro S
  rcases coord_box_of_ball hq with ⟨hqx1, hqx2, hqy1, hqy2⟩
  rcases coord_box_of_ball hr1 with ⟨hr1x1, hr1x2, hr1y1, hr1y2⟩
  rcases coord_box_of_ball hr2 with ⟨hr2x1, hr2x2, hr2y1, hr2y2⟩
  have hne_im : ∀ a b : ℂ, a.im ≠ b.im → a ≠ b := fun a b h heq => h (congrArg Complex.im heq)
  have hne_re : ∀ a b : ℂ, a.re ≠ b.re → a ≠ b := fun a b h heq => h (congrArg Complex.re heq)
  have hcard : S.card = 6 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact hne_im _ _ (by simp; linarith only [hr2y1])
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_re _ _ (by simp; linarith only [hr1x2, hr2x1]),
        hne_re _ _ (by simp; linarith only [hr1x2, hr2x1])⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_im _ _ (by simp; linarith only [hr1y1]),
        hne_re _ _ (by linarith only [hr1x2, hr2x1]),
        hne_re _ _ (by simp; linarith only [hr1x2, hr2x1])⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_re _ _ (by simp; linarith only [hqx1, hr1x2]),
        hne_re _ _ (by simp; linarith only [hqx1, hr1x2]),
        hne_re _ _ (by simp; linarith only [hqx2, hr2x1]),
        hne_re _ _ (by simp; linarith only [hqx2, hr2x1])⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_im _ _ (by simp; linarith only [hqy1]),
        hne_re _ _ (by linarith only [hqx1, hr1x2]),
        hne_re _ _ (by simp; linarith only [hqx1, hr1x2]),
        hne_re _ _ (by linarith only [hqx2, hr2x1]),
        hne_re _ _ (by simp; linarith only [hqx2, hr2x1])⟩
  have hS_roots : ∀ z ∈ S, fC.IsRoot z := by
    intro z hz
    rw [Polynomial.IsRoot, eval_fC, ← aeval_witnessPoly]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hq0
    · exact aeval_witnessPoly_conj hq0
    · exact hr10
    · exact aeval_witnessPoly_conj hr10
    · exact hr20
    · exact aeval_witnessPoly_conj hr20
  have hfC_ne : fC ≠ 0 := fC_monic_and_deg.1.ne_zero
  have hsub : S.val ⊆ fC.roots := by
    rw [Multiset.subset_iff]
    intro z hz
    exact (Polynomial.mem_roots hfC_ne).mpr (hS_roots z hz)
  have hdvd : (∏ z ∈ S, (Polynomial.X - Polynomial.C z)) ∣ fC :=
    Finset.prod_dvd_of_coprime (fun x _ y _ hxy =>
      Polynomial.pairwise_coprime_X_sub_C Function.injective_id hxy)
      (fun z hz => Polynomial.dvd_iff_isRoot.mpr (hS_roots z hz))
  rcases hdvd with ⟨Q, hQ⟩
  have hp_monic : (∏ z ∈ S, (Polynomial.X - Polynomial.C z)).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun z _ => Polynomial.monic_X_sub_C z)
  have hp_deg : (∏ z ∈ S, (Polynomial.X - Polynomial.C z)).natDegree = 6 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun z _ => Polynomial.monic_X_sub_C z)]
    simp [hcard]
  have hQ_ne : Q ≠ 0 := fun h => hfC_ne (by simp [hQ, h])
  have hQ_deg : Q.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hQ
    rw [fC_monic_and_deg.2, Polynomial.natDegree_mul hp_monic.ne_zero hQ_ne, hp_deg] at this
    omega
  have hQ1 : Q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg] at hQ ⊢
    have hlc := congrArg Polynomial.leadingCoeff hQ
    rw [fC_monic_and_deg.1.leadingCoeff, Polynomial.leadingCoeff_mul, hp_monic.leadingCoeff,
      one_mul, Polynomial.leadingCoeff_C] at hlc
    rw [← hlc, Polynomial.C_1]
  have hfac : fC = ∏ z ∈ S, (Polynomial.X - Polynomial.C z) := by rw [hQ, hQ1, mul_one]
  clear hsub
  refine ⟨hcard, fun z => ?_, hfac⟩
  rw [aeval_witnessPoly, ← eval_fC, hfac, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

private theorem witnessPoly_irreducible :
    Irreducible witnessPoly ∧ Irreducible (witnessPoly.map (Int.castRingHom ℚ)) := by
  suffices hirrZ : Irreducible witnessPoly by
    exact ⟨hirrZ, (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      witnessPoly_monic_and_deg.1.isPrimitive).mp hirrZ⟩
  obtain ⟨⟨q, hq, hq0⟩, ⟨r1, hr1, hr10⟩, ⟨r2, hr2, hr20⟩⟩ := three_upper_roots
  obtain ⟨hcard, hroots, hfac⟩ := witnessPoly_six_roots_eq hq hq0 hr1 hr10 hr2 hr20
  rcases coord_box_of_ball hq with ⟨hqx1, hqx2, hqy1, hqy2⟩
  rcases coord_box_of_ball hr1 with ⟨hr1x1, hr1x2, hr1y1, hr1y2⟩
  rcases coord_box_of_ball hr2 with ⟨hr2x1, hr2x2, hr2y1, hr2y2⟩
  have hmq2 : (210262 / 100000 : ℝ) < ‖q‖ ^ 2 ∧ ‖q‖ ^ 2 < 210265 / 100000 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    exact ⟨by nlinarith only [hqx1, hqy1], by nlinarith only [hqx1, hqx2, hqy1, hqy2]⟩
  have hmr1 : (105380 / 100000 : ℝ) < ‖r1‖ ^ 2 ∧ ‖r1‖ ^ 2 < 105386 / 100000 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    exact ⟨by nlinarith only [hr1x2, hr1y1], by nlinarith only [hr1x1, hr1x2, hr1y1, hr1y2]⟩
  have hmr2 : (90258 / 100000 : ℝ) < ‖r2‖ ^ 2 ∧ ‖r2‖ ^ 2 < 90263 / 100000 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    exact ⟨by nlinarith only [hr2x1, hr2y1], by nlinarith only [hr2x1, hr2x2, hr2y1, hr2y2]⟩
  have hnot_unit : ¬ IsUnit witnessPoly := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [witnessPoly_monic_and_deg.2.1] at this
    omega
  refine ⟨hnot_unit, fun g h hgh => ?_⟩
  have hg0 : g ≠ 0 := fun hz => witnessPoly_monic_and_deg.1.ne_zero (by simp [hgh, hz])
  have hh0 : h ≠ 0 := fun hz => witnessPoly_monic_and_deg.1.ne_zero (by simp [hgh, hz])
  have hdeg_sum : g.natDegree + h.natDegree = 6 := by
    have := congrArg Polynomial.natDegree hgh
    rw [witnessPoly_monic_and_deg.2.1, Polynomial.natDegree_mul hg0 hh0] at this; exact this.symm
  have hunit_lc : g.leadingCoeff * h.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hgh
    rw [witnessPoly_monic_and_deg.1.leadingCoeff, Polynomial.leadingCoeff_mul] at this
    exact this.symm
  have hno_factor : ∀ p : Polynomial ℤ, p ∣ witnessPoly → p.leadingCoeff ^ 2 = 1 →
      1 ≤ p.natDegree → p.natDegree ≤ 3 → False := by
    intro p hp hplc hp1 hp3
    have hp_odd_false : p.natDegree = 1 ∨ p.natDegree = 3 → False := by
      intro hodd
      let pR : Polynomial ℝ := p.map (Int.castRingHom ℝ)
      have hex_real : ∃ x : ℝ, pR.eval x = 0 := by
        have hlc : p.leadingCoeff = 1 ∨ p.leadingCoeff = -1 := sq_eq_one_iff.mp hplc
        have hdegR : pR.natDegree = p.natDegree := by
          refine Polynomial.natDegree_map_eq_of_injective Int.cast_injective p
        have hlcR : pR.leadingCoeff = (p.leadingCoeff : ℝ) := by
          rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hdegR, Polynomial.coeff_map]
          rfl
        let R : ℝ := 1 + ∑ i ∈ Finset.range pR.natDegree, |pR.coeff i|
        have hR1 : 1 ≤ R :=
          le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        have htail : ∀ x : ℝ, |x| = R →
            |∑ i ∈ Finset.range pR.natDegree, pR.coeff i * x ^ i| < R ^ pR.natDegree := by
          intro x hx
          have hpow : 1 ≤ R ^ (pR.natDegree - 1) := one_le_pow₀ hR1
          calc |∑ i ∈ Finset.range pR.natDegree, pR.coeff i * x ^ i|
              ≤ ∑ i ∈ Finset.range pR.natDegree, |pR.coeff i| * R ^ (pR.natDegree - 1) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i hi => ?_))
                rw [abs_mul, abs_pow, hx]
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ hR1 (by have := Finset.mem_range.mp hi; omega)) (abs_nonneg _)
            _ = (R - 1) * R ^ (pR.natDegree - 1) := by rw [← Finset.sum_mul]; simp [R]
            _ < R * R ^ (pR.natDegree - 1) :=
                mul_lt_mul_of_pos_right (by linarith only) (by positivity)
            _ = R ^ pR.natDegree := by
                rw [← pow_succ']
                congr 1
                rcases hodd with h1 | h3 <;> omega
        have hoddpow : (-R) ^ pR.natDegree = -(R ^ pR.natDegree) := by
          rcases hodd with h1 | h3 <;> rw [hdegR] <;> [rw [h1]; rw [h3]] <;> ring
        have heval_split : ∀ x : ℝ, pR.eval x = pR.leadingCoeff * x ^ pR.natDegree +
            ∑ i ∈ Finset.range pR.natDegree, pR.coeff i * x ^ i := by
          intro x
          rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm,
            Polynomial.leadingCoeff]
        have hpos_neg : ∃ a b : ℝ, a ≤ b ∧ pR.eval a ≤ 0 ∧ 0 ≤ pR.eval b := by
          have htpos := abs_lt.mp (htail R (abs_of_pos (by linarith only [hR1])))
          have htneg :=
            abs_lt.mp (htail (-R) (by rw [abs_neg, abs_of_pos (by linarith only [hR1])]))
          rcases hlc with h1 | h1
          · refine ⟨-R, R, by linarith only [hR1], ?_, ?_⟩
            · rw [heval_split, hlcR, h1, Int.cast_one, one_mul, hoddpow]; linarith only [htneg.2]
            · rw [heval_split, hlcR, h1, Int.cast_one, one_mul]; linarith only [htpos.1]
          · have hqR : pR.eval R ≤ 0 := by
              rw [heval_split, hlcR, h1, Int.cast_neg, Int.cast_one, neg_one_mul]
              linarith only [htpos.2]
            have hqnR : 0 ≤ pR.eval (-R) := by
              rw [heval_split, hlcR, h1, Int.cast_neg, Int.cast_one, neg_one_mul, hoddpow]
              linarith only [htneg.1]
            have hivt := intermediate_value_Icc' (by linarith only [hR1] : -R ≤ R)
              pR.continuous.continuousOn
            rcases hivt ⟨hqR, hqnR⟩ with ⟨x, _, hx⟩
            exact ⟨x, x, le_rfl, hx.le, hx.ge⟩
        rcases hpos_neg with ⟨a, b, hab, ha, hb⟩
        rcases intermediate_value_Icc hab pR.continuous.continuousOn ⟨ha, hb⟩ with ⟨x, _, hx⟩
        exact ⟨x, hx⟩
      rcases hex_real with ⟨x, hx⟩
      rcases hp with ⟨k, hk⟩
      have hfx : Polynomial.aeval (x : ℂ) witnessPoly = 0 := by
        have hpx : Polynomial.aeval (x : ℂ) p = 0 := by
          have h0 : ((pR.eval x : ℝ) : ℂ) = 0 := by rw [hx, Complex.ofReal_zero]
          rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range] at h0
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
          simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
            Complex.ofReal_intCast, eq_intCast] using h0
        rw [hk, map_mul, hpx, zero_mul]
      have hmem := (hroots (x : ℂ)).mp hfx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h <;>
        (have := congrArg Complex.im h; simp at this)
      · linarith only [this, hqy1]
      · linarith only [this, hqy1]
      · linarith only [this, hqy1, hr1y1]
      · linarith only [this, hr1y1]
      · linarith only [this, hr2y1]
      · linarith only [this, hr2y1]
    have hp2 : p.natDegree = 2 := by
      by_cases h2 : p.natDegree = 2
      · exact h2
      · exfalso; exact hp_odd_false (by omega)
    let pC : Polynomial ℂ := p.map (Int.castRingHom ℂ)
    have hpC_deg : pC.natDegree = 2 :=
      (Polynomial.natDegree_map_eq_of_injective Int.cast_injective p).trans hp2
    have hpC_dne : pC.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (fun h => by simp [h] at hpC_deg), hpC_deg]
      norm_num
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root pC hpC_dne
    have hpw : Polynomial.aeval w p = 0 := by
      simpa [pC, Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hw
    have hpw_bar : Polynomial.aeval (starRingEnd ℂ w) p = 0 := by
      have := congrArg (starRingEnd ℂ) hpw
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at this ⊢
      simpa only [map_sum, map_mul, map_pow, map_zero, eq_intCast, map_intCast] using this
    have hfw : Polynomial.aeval w witnessPoly = 0 := by
      rcases hp with ⟨k, hk⟩
      rw [hk, map_mul, hpw, zero_mul]
    have hw_im : w.im ≠ 0 := by
      have hmem := (hroots w).mp hfw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · linarith only [hqy1]
      · linarith only [hqy1]
      · linarith only [hr1y1]
      · linarith only [hr1y1]
      · linarith only [hr2y1]
      · linarith only [hr2y1]
    have hw_ne : w ≠ starRingEnd ℂ w := fun h =>
      hw_im (by have := congrArg Complex.im h; rw [Complex.conj_im] at this; linarith only [this])
    have hdvd2 : (Polynomial.X - Polynomial.C w) *
        (Polynomial.X - Polynomial.C (starRingEnd ℂ w)) ∣ pC :=
      IsCoprime.mul_dvd (Polynomial.pairwise_coprime_X_sub_C Function.injective_id hw_ne)
        (Polynomial.dvd_iff_isRoot.mpr hw)
        (Polynomial.dvd_iff_isRoot.mpr (by
          simpa [pC, Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hpw_bar))
    rcases hdvd2 with ⟨u, hu⟩
    have hu_eq : u = Polynomial.C (p.leadingCoeff : ℂ) := by
      have hmon : ((Polynomial.X - Polynomial.C w) *
          (Polynomial.X - Polynomial.C (starRingEnd ℂ w))).Monic :=
        (Polynomial.monic_X_sub_C w).mul (Polynomial.monic_X_sub_C _)
      have hmd : ((Polynomial.X - Polynomial.C w) *
          (Polynomial.X - Polynomial.C (starRingEnd ℂ w))).natDegree = 2 := by
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero w)
          (Polynomial.X_sub_C_ne_zero _), Polynomial.natDegree_X_sub_C,
          Polynomial.natDegree_X_sub_C]
      have hu0 : u ≠ 0 := fun hz => by simp [hu, hz] at hpC_deg
      have hud : u.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hu
        rw [hpC_deg, Polynomial.natDegree_mul hmon.ne_zero hu0, hmd] at this
        omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hud] at hu ⊢
      have hlc := congrArg Polynomial.leadingCoeff hu
      rw [Polynomial.leadingCoeff_mul, hmon.leadingCoeff, one_mul,
        Polynomial.leadingCoeff_C] at hlc
      have hpClc : pC.leadingCoeff = (p.leadingCoeff : ℂ) := by
        rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hpC_deg, hp2, Polynomial.coeff_map]
        rfl
      rw [← hlc, hpClc]
    have hcoeff0 : |(p.coeff 0 : ℝ)| = ‖w‖ ^ 2 := by
      have he0 := congrArg (Polynomial.eval 0) hu
      rw [hu_eq] at he0
      simp only [pC, Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_mul_neg] at he0
      have hnorm := congrArg (fun z : ℂ => ‖z‖) he0
      have hlc1 : ‖(p.leadingCoeff : ℂ)‖ = 1 := by
        rcases sq_eq_one_iff.mp hplc with h1 | h1 <;> rw [h1] <;> norm_num
      rw [norm_mul, norm_mul, RCLike.norm_conj, hlc1, mul_one, ← sq] at hnorm
      have hc0n : ‖(Int.castRingHom ℂ) (p.coeff 0)‖ = |(p.coeff 0 : ℝ)| :=
        Complex.norm_intCast (p.coeff 0)
      rw [hc0n] at hnorm; exact hnorm
    have hnot_int : ∀ m : ℤ, (m : ℝ) ≠ ‖w‖ ^ 2 := by
      intro m hm
      have hmem := (hroots w).mp hfw
      have hwn : ‖w‖ ^ 2 = ‖q‖ ^ 2 ∨ ‖w‖ ^ 2 = ‖r1‖ ^ 2 ∨ ‖w‖ ^ 2 = ‖r2‖ ^ 2 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rcases hwn with h1 | h1 | h1
      · rw [h1] at hm
        have : (2 : ℤ) < m ∧ m < 3 :=
          ⟨by exact_mod_cast (show (2 : ℝ) < (m : ℝ) by linarith only [hm, hmq2.1]),
           by exact_mod_cast (show (m : ℝ) < 3 by linarith only [hm, hmq2.2])⟩
        omega
      · rw [h1] at hm
        have : (1 : ℤ) < m ∧ m < 2 :=
          ⟨by exact_mod_cast (show (1 : ℝ) < (m : ℝ) by linarith only [hm, hmr1.1]),
           by exact_mod_cast (show (m : ℝ) < 2 by linarith only [hm, hmr1.2])⟩
        omega
      · rw [h1] at hm
        have : (0 : ℤ) < m ∧ m < 1 :=
          ⟨by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith only [hm, hmr2.1]),
           by exact_mod_cast (show (m : ℝ) < 1 by linarith only [hm, hmr2.2])⟩
        omega
    exact hnot_int |p.coeff 0| (by push_cast; exact hcoeff0)
  by_cases hg0d : g.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg0d]
    have hlc : g.leadingCoeff = 1 ∨ g.leadingCoeff = -1 :=
      Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hunit_lc)
    rw [Polynomial.leadingCoeff, hg0d] at hlc
    rcases hlc with h1 | h1 <;> rw [h1]
    · exact isUnit_one
    · rw [map_neg, map_one]; exact isUnit_one.neg
  · by_cases hh0d : h.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hh0d]
      have hlc : h.leadingCoeff = 1 ∨ h.leadingCoeff = -1 :=
        Int.isUnit_iff.mp (IsUnit.of_mul_eq_one_right _ hunit_lc)
      rw [Polynomial.leadingCoeff, hh0d] at hlc
      rcases hlc with h1 | h1 <;> rw [h1]
      · exact isUnit_one
      · rw [map_neg, map_one]; exact isUnit_one.neg
    · exfalso
      rcases (show g.natDegree ≤ 3 ∨ h.natDegree ≤ 3 by omega) with hle | hle
      · have hglc : g.leadingCoeff ^ 2 = 1 := by
          rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hunit_lc) with h1 | h1 <;>
            rw [h1] <;> norm_num
        exact hno_factor g ⟨h, hgh⟩ hglc (by omega) hle
      · have hhlc : h.leadingCoeff ^ 2 = 1 := by
          rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one_right _ hunit_lc) with h1 | h1 <;>
            rw [h1] <;> norm_num
        exact hno_factor h ⟨g, by rw [hgh, mul_comm]⟩ hhlc (by omega) hle

private theorem minpoly_int_dvd {z : ℂ} (hz : IsIntegral ℤ z) {P : Polynomial ℤ}
    (hP : Polynomial.aeval z P = 0) : minpoly ℤ z ∣ P := by
  have hm : (minpoly ℤ z).Monic := minpoly.monic hz
  have hQint : IsIntegral ℚ z := IsIntegral.tower_top (R := ℤ) hz
  have hQm : (minpoly ℚ z).Monic := minpoly.monic hQint
  have hmz0 : Polynomial.aeval z ((minpoly ℤ z).map (algebraMap ℤ ℚ)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]; exact minpoly.aeval ℤ z
  have hdvd1 : minpoly ℚ z ∣ (minpoly ℤ z).map (algebraMap ℤ ℚ) := minpoly.dvd ℚ z hmz0
  let g0 : Polynomial ℤ :=
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ z)
  obtain ⟨b, hb0, hb⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ z)
  have hb_eq : g0.map (Int.castRingHom ℚ) = Polynomial.C (b : ℚ) * minpoly ℚ z := by
    have hb1 : g0.map (algebraMap ℤ ℚ) = b • minpoly ℚ z := hb
    rwa [Algebra.smul_def, Polynomial.algebraMap_apply] at hb1
  have hb_ne : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hb0)
  have hg0_ne : g0 ≠ 0 := fun h => by
    rw [h, Polynomial.map_zero] at hb_eq
    exact hQm.ne_zero ((mul_eq_zero.mp hb_eq.symm).resolve_left
      (by simpa only [Polynomial.C_eq_zero] using hb_ne))
  have hc_ne : (g0.content : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mt Polynomial.content_eq_zero_iff.mp hg0_ne)
  have hprim_eq : g0.primPart.map (Int.castRingHom ℚ) =
      Polynomial.C ((b : ℚ) / (g0.content : ℚ)) * minpoly ℚ z := by
    have h2 := congrArg (Polynomial.map (Int.castRingHom ℚ)) g0.eq_C_content_mul_primPart
    rw [Polynomial.map_mul, Polynomial.map_C] at h2
    have h3 := congrArg (fun p => Polynomial.C (g0.content : ℚ)⁻¹ * p) (h2.symm.trans hb_eq)
    simp only [eq_intCast, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc_ne,
      Polynomial.C_1, one_mul] at h3
    rwa [div_eq_inv_mul]
  have hbc_ne : (b : ℚ) / (g0.content : ℚ) ≠ 0 := div_ne_zero hb_ne hc_ne
  have hdvdZ : g0.primPart ∣ minpoly ℤ z := by
    refine (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _
      g0.isPrimitive_primPart).mpr ?_
    rcases hdvd1 with ⟨u, hu⟩
    refine ⟨Polynomial.C ((b : ℚ) / (g0.content : ℚ))⁻¹ * u, ?_⟩
    rw [show (minpoly ℤ z).map (Int.castRingHom ℚ) = minpoly ℚ z * u from hu, hprim_eq,
      mul_comm (Polynomial.C _) (minpoly ℚ z), mul_assoc (minpoly ℚ z),
      ← mul_assoc (Polynomial.C _) (Polynomial.C _), ← Polynomial.C_mul, mul_inv_cancel₀ hbc_ne,
      Polynomial.C_1, one_mul]
  have hlcu : g0.primPart.leadingCoeff = 1 ∨ g0.primPart.leadingCoeff = -1 := by
    rcases hdvdZ with ⟨v, hv⟩
    have hlc := congrArg Polynomial.leadingCoeff hv
    rw [hm.leadingCoeff, Polynomial.leadingCoeff_mul] at hlc
    exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hlc.symm)
  let g : Polynomial ℤ := Polynomial.C g0.primPart.leadingCoeff * g0.primPart
  have hgmon : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    rcases hlcu with h | h <;> simp [h]
  have hgmap : g.map (algebraMap ℤ ℚ) = minpoly ℚ z := by
    have h1 : g.map (Int.castRingHom ℚ) =
        Polynomial.C ((g0.primPart.leadingCoeff : ℚ) * ((b : ℚ) / (g0.content : ℚ))) *
          minpoly ℚ z := by
      rw [Polynomial.map_mul, Polynomial.map_C, eq_intCast, hprim_eq, ← mul_assoc,
        ← Polynomial.C_mul]
    have hlc2 := congrArg Polynomial.leadingCoeff h1
    have hgm : (g.map (Int.castRingHom ℚ)).leadingCoeff = 1 := (hgmon.map _).leadingCoeff
    rw [hgm, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hQm.leadingCoeff,
      mul_one] at hlc2
    rw [← hlc2, Polynomial.C_1, one_mul] at h1
    exact h1
  have hgdeg : g.degree = (minpoly ℚ z).degree := by
    rw [← hgmap]; exact (hgmon.degree_map (algebraMap ℤ ℚ)).symm
  have hg0 : Polynomial.aeval z g = 0 := by
    have : Polynomial.aeval z (g.map (algebraMap ℤ ℚ)) = 0 := by
      rw [hgmap]; exact minpoly.aeval ℚ z
    rwa [Polynomial.aeval_map_algebraMap] at this
  have hle : (minpoly ℤ z).degree ≤ (minpoly ℚ z).degree := by
    rw [← hgdeg]; exact minpoly.min ℤ z hgmon hg0
  have heqQ : (minpoly ℤ z).map (algebraMap ℤ ℚ) = minpoly ℚ z := by
    rcases hdvd1 with ⟨u, hu⟩
    have hm_map : ((minpoly ℤ z).map (algebraMap ℤ ℚ)).Monic := hm.map _
    have hu0 : u ≠ 0 := fun h => hm_map.ne_zero (by rw [hu, h, mul_zero])
    have hnd : (minpoly ℤ z).natDegree ≤ (minpoly ℚ z).natDegree :=
      Polynomial.natDegree_le_natDegree hle
    have hsum : (minpoly ℤ z).natDegree = (minpoly ℚ z).natDegree + u.natDegree := by
      have := congrArg Polynomial.natDegree hu
      rwa [hm.natDegree_map, Polynomial.natDegree_mul hQm.ne_zero hu0] at this
    have hud0 : u.natDegree = 0 := by omega
    have hulc : u.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hu
      rw [hm_map.leadingCoeff, Polynomial.leadingCoeff_mul, hQm.leadingCoeff, one_mul] at this
      exact this.symm
    have hu1 : u = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hud0]
      rw [Polynomial.leadingCoeff, hud0] at hulc; simp [hulc]
    rw [hu, hu1, mul_one]
  have hdvdP : (minpoly ℤ z).map (Int.castRingHom ℚ) ∣ P.map (Int.castRingHom ℚ) := by
    have h1 : minpoly ℚ z ∣ P.map (algebraMap ℤ ℚ) :=
      minpoly.dvd ℚ z (by rwa [Polynomial.aeval_map_algebraMap])
    rw [← heqQ] at h1; exact h1
  have hmod : (P %ₘ minpoly ℤ z).map (Int.castRingHom ℚ) = 0 := by
    rw [Polynomial.map_modByMonic _ hm]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hm.map _)).mpr hdvdP
  exact (Polynomial.modByMonic_eq_zero_iff_dvd hm).mp
    (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hmod))

private theorem witnessRoot_ball {q : ℂ} (hq : IsWitnessRoot q) :
    ‖q - ⟨200216 / 1000000, 1436157 / 1000000⟩‖ < 2 / 1000000 ∧
    200214 / 1000000 < q.re ∧ q.re < 200218 / 1000000 ∧
    1436155 / 1000000 < q.im ∧ q.im < 1436159 / 1000000 ∧
    210262 / 100000 < ‖q‖ ^ 2 ∧ ‖q‖ ^ 2 < 210265 / 100000 ∧
    145004 / 100000 < ‖q‖ ∧ ‖q‖ < 145006 / 100000 := by
  obtain ⟨⟨q0, hq0, hq0r⟩, ⟨r1, hr1, hr1r⟩, ⟨r2, hr2, hr2r⟩⟩ := three_upper_roots
  obtain ⟨_, hroots, _⟩ := witnessPoly_six_roots_eq hq0 hq0r hr1 hr1r hr2 hr2r
  rcases coord_box_of_ball hq0 with ⟨hqx1, hqx2, hqy1, hqy2⟩
  rcases coord_box_of_ball hr1 with ⟨_, _, hr1y1, hr1y2⟩
  rcases coord_box_of_ball hr2 with ⟨_, _, hr2y1, hr2y2⟩
  have heq : q = q0 := by
    have hmem := (hroots q).mp hq.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso; have := hq.2.2; simp at this; linarith only [this, hqy1]
    · exfalso; linarith only [hq.2.2, hr1y2]
    · exfalso; have := hq.2.2; simp at this; linarith only [this, hr1y1]
    · exfalso; linarith only [hq.2.2, hr2y2]
    · exfalso; have := hq.2.2; simp at this; linarith only [this, hr2y1]
  subst heq
  have hmq2_lo : (210262 / 100000 : ℝ) < ‖q‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith only [hqx1, hqy1]
  have hmq2_hi : ‖q‖ ^ 2 < 210265 / 100000 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith only [hqx1, hqx2, hqy1, hqy2]
  have hmq_lo : (145004 / 100000 : ℝ) < ‖q‖ :=
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg q) (by linarith only [hmq2_lo])
  have hmq_hi : ‖q‖ < 145006 / 100000 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith only [hmq2_hi])
  exact ⟨hq0, by linarith only [hqx1], by linarith only [hqx2], by linarith only [hqy1],
    by linarith only [hqy2], hmq2_lo, hmq2_hi, hmq_lo, hmq_hi⟩

/-- Irreducibility, minimal-polynomial identification, unique witness root `q_*`, and full six-root
conjugate spectrum of `f(X) = X^6 + 2 X^4 + X^3 + X^2 + 2`: `q_* ∈ X_2 \ ℝ` is a degree-`6`
algebraic integer of norm `2` with `‖q_*‖ > √2`, a second expanding conjugate pair `‖r_1‖ > 1`
(so `q_*` is **not** a complex Pisot number), and a contracting conjugate pair `‖r_2‖ < 1` (so `q_*`
is neither an algebraic unit nor all-conjugates-expanding). -/
theorem witnessPoly_irreducible_and_spectrum :
    witnessPoly.Monic ∧
    witnessPoly.natDegree = 6 ∧
    witnessPoly.coeff 0 = 2 ∧
    Irreducible witnessPoly ∧
    Irreducible (witnessPoly.map (Int.castRingHom ℚ)) ∧
    (∃! q : ℂ, IsWitnessRoot q) ∧
    ∀ q : ℂ, IsWitnessRoot q →
      IsIntegral ℤ q ∧
      minpoly ℤ q = witnessPoly ∧
      q ∈ canonicalLens 2 ∧
      q ∉ Set.range Complex.ofReal ∧
      Real.sqrt 2 < ‖q‖ ∧
      ¬ IsComplexPisot q ∧
      ¬ IsIntegral ℤ q⁻¹ ∧
      (∃ r1 : ℂ, Polynomial.aeval r1 (minpoly ℤ q) = 0 ∧
        r1 ≠ q ∧ r1 ≠ starRingEnd ℂ q ∧ 1 < ‖r1‖) ∧
      (∃ r2 : ℂ, Polynomial.aeval r2 (minpoly ℤ q) = 0 ∧ ‖r2‖ < 1) := by
  obtain ⟨hmon, hdeg, hc0⟩ := witnessPoly_monic_and_deg
  obtain ⟨hirrZ, hirrQ⟩ := witnessPoly_irreducible
  obtain ⟨⟨q0, hq0, hq0r⟩, ⟨r1, hr1, hr1r⟩, ⟨r2, hr2, hr2r⟩⟩ := three_upper_roots
  rcases coord_box_of_ball hq0 with ⟨hq0x1, _, hq0y1, _⟩
  have hq0W : IsWitnessRoot q0 := ⟨hq0r, by linarith only [hq0x1], by linarith only [hq0y1]⟩
  have hexu : ∃! q : ℂ, IsWitnessRoot q := by
    refine ⟨q0, hq0W, fun q hq => ?_⟩
    obtain ⟨_, hroots, _⟩ := witnessPoly_six_roots_eq hq0 hq0r hr1 hr1r hr2 hr2r
    rcases coord_box_of_ball hr1 with ⟨_, _, hr1y1, hr1y2⟩
    rcases coord_box_of_ball hr2 with ⟨_, _, hr2y1, hr2y2⟩
    have hmem := (hroots q).mp hq.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso; have := hq.2.2; simp at this; linarith only [this, hq0y1]
    · exfalso; linarith only [hq.2.2, hr1y2]
    · exfalso; have := hq.2.2; simp at this; linarith only [this, hr1y1]
    · exfalso; linarith only [hq.2.2, hr2y2]
    · exfalso; have := hq.2.2; simp at this; linarith only [this, hr2y1]
  refine ⟨hmon, hdeg, hc0, hirrZ, hirrQ, hexu, fun q hq => ?_⟩
  obtain ⟨_, hqx1, hqx2, hqy1, _, hmq2_lo, hmq2_hi, hmq_lo, _⟩ := witnessRoot_ball hq
  have hint : IsIntegral ℤ q := ⟨witnessPoly, hmon, hq.1⟩
  have hmin : minpoly ℤ q = witnessPoly := by
    have hm_mon : (minpoly ℤ q).Monic := minpoly.monic hint
    rcases minpoly_int_dvd hint hq.1 with ⟨u, hu⟩
    rcases hirrZ.isUnit_or_isUnit hu with h1 | h2
    · exfalso
      have hd0 := Polynomial.natDegree_eq_zero_of_isUnit h1
      have hle : minpoly ℤ q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm_mon hd0
      have := minpoly.aeval ℤ q; rw [hle, map_one] at this; exact one_ne_zero this
    · have hd0 := Polynomial.natDegree_eq_zero_of_isUnit h2
      have hlc : u.leadingCoeff = 1 := by
        have := congrArg Polynomial.leadingCoeff hu
        rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, hm_mon.leadingCoeff, one_mul] at this
        exact this.symm
      have hu1 : u = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
        rw [Polynomial.leadingCoeff, hd0] at hlc; simp [hlc]
      rw [hu, hu1, mul_one]
  have hlens : q ∈ canonicalLens 2 := by
    rw [canonicalLens_quad_iff]
    refine ⟨by linarith only [hmq_lo], ?_⟩
    rw [abs_of_pos hq.2.1]
    norm_num
    linarith only [hmq2_hi, hqx2]
  have hnreal : q ∉ Set.range Complex.ofReal := by
    rw [mem_range_ofReal_iff]
    linarith only [hqy1]
  have hsqrt2 : Real.sqrt 2 < ‖q‖ := by
    rw [← Real.sqrt_sq (norm_nonneg q)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith only [hmq2_lo])
  rcases coord_box_of_ball hr1 with ⟨hr1x1, hr1x2, hr1y1, hr1y2⟩
  rcases coord_box_of_ball hr2 with ⟨hr2x1, hr2x2, hr2y1, hr2y2⟩
  have hr1_gt1 : 1 < ‖r1‖ := by
    have : (1 : ℝ) ^ 2 < ‖r1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith only [hr1x2, hr1y1]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg r1) this
  have hr2_lt1 : ‖r2‖ < 1 := by
    have : ‖r2‖ ^ 2 < (1 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith only [hr2x1, hr2x2, hr2y1, hr2y2]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) this
  have hr1_neq : r1 ≠ q := fun h => by
    have := congrArg Complex.re h; linarith only [this, hr1x2, hqx1]
  have hr1_nebar : r1 ≠ starRingEnd ℂ q := fun h => by
    have := congrArg Complex.re h; simp at this; linarith only [this, hr1x2, hqx1]
  have hnot_pisot : ¬ IsComplexPisot q := by
    intro hp
    have := hp.2.2.2 r1 (by rwa [hmin]) hr1_neq hr1_nebar
    linarith only [this, hr1_gt1]
  have hnot_unit : ¬ IsIntegral ℤ q⁻¹ := by
    rintro ⟨g, hgmon, hg0⟩
    have hq_ne : q ≠ 0 := fun h => by
      have := hq.2.1; rw [h, Complex.zero_re] at this; linarith only [this]
    let d : ℕ := g.natDegree
    let gr : Polynomial ℤ := ∑ i ∈ Finset.range (d + 1), Polynomial.C (g.coeff (d - i)) *
      Polynomial.X ^ i
    have hgr0 : gr.coeff 0 = 1 := by
      simp only [gr, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single 0 (fun b _ hb => if_neg hb.symm) (by simp)]
      simp only [↓reduceIte, Nat.sub_zero]
      exact hgmon.leadingCoeff
    have hgr_q : Polynomial.aeval q gr = 0 := by
      have h0 : Polynomial.aeval q⁻¹ g = 0 := hg0
      have h1 : q ^ d * Polynomial.aeval q⁻¹ g = 0 := by rw [h0, mul_zero]
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at h1
      have h1' : q ^ d * ∑ i ∈ Finset.range (d + 1), (g.coeff i : ℂ) * q⁻¹ ^ i = 0 := by
        simpa only [eq_intCast] using h1
      rw [Finset.mul_sum, ← Finset.sum_range_reflect] at h1'
      simp only [gr, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      rw [← h1']
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hle : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : d + 1 - 1 - i = d - i := by omega
      rw [hsub, eq_intCast]
      have hpow : q ^ d * q⁻¹ ^ (d - i) = q ^ i := by
        have hne : q ^ (d - i) ≠ 0 := pow_ne_zero _ hq_ne
        have hsplit : q ^ d = q ^ i * q ^ (d - i) := by rw [← pow_add]; congr 1; omega
        rw [hsplit, inv_pow, mul_assoc, mul_inv_cancel₀ hne, mul_one]
      rw [← mul_assoc, mul_comm (q ^ d), mul_assoc, hpow]
    have hdvdZ : witnessPoly ∣ gr := by rw [← hmin]; exact minpoly_int_dvd hint hgr_q
    rcases hdvdZ with ⟨k, hk⟩
    have hc0_eq := congrArg (fun p : Polynomial ℤ => p.coeff 0) hk
    rw [hgr0, Polynomial.mul_coeff_zero, hc0] at hc0_eq
    omega
  exact ⟨hint, hmin, hlens, hnreal, hsqrt2, hnot_pisot, hnot_unit,
    ⟨r1, by rwa [hmin], hr1_neq, hr1_nebar, hr1_gt1⟩,
    ⟨r2, by rwa [hmin], hr2_lt1⟩⟩

/-! ### Section 4: The 21-State Invariant Trap, `{5, 8}` Bicycle, and Main Resolutions -/

private def stateEval (q : ℂ) (s : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : ℂ :=
  let (a0, a1, a2, a3, a4, a5) := s
  (a0 : ℂ) + (a1 : ℂ) * q + (a2 : ℂ) * q ^ 2 + (a3 : ℂ) * q ^ 3 +
    (a4 : ℂ) * q ^ 4 + (a5 : ℂ) * q ^ 5

private def stateStep (s : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (e : ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  let (a0, a1, a2, a3, a4, a5) := s
  (-2 * a5 - e, a0, a1 - a5, a2 - a5, a3 - 2 * a5, a4)

private theorem stateStep_eval {q : ℂ} (hq : Polynomial.aeval q witnessPoly = 0)
    (s : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (e : ℤ) :
    stateEval q (stateStep s e) = q * stateEval q s - (e : ℂ) := by
  rcases s with ⟨a0, a1, a2, a3, a4, a5⟩
  have hq6 : q ^ 6 = -(2 * q ^ 4 + q ^ 3 + q ^ 2 + 2) := by
    rw [aeval_witnessPoly] at hq
    linear_combination hq
  simp only [stateEval, stateStep]
  push_cast
  linear_combination -(a5 : ℂ) * hq6

private theorem coordL1_stateEval (q : ℂ) (s : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :
    coordL1 q (stateEval q s) =
      let (a0, a1, a2, a3, a4, a5) := s
      (a0 : ℝ) * coordL1 q 1 + (a1 : ℝ) * coordL1 q q + (a2 : ℝ) * coordL1 q (q ^ 2) +
        (a3 : ℝ) * coordL1 q (q ^ 3) + (a4 : ℝ) * coordL1 q (q ^ 4) +
        (a5 : ℝ) * coordL1 q (q ^ 5) := by
  rcases s with ⟨a0, a1, a2, a3, a4, a5⟩
  simp only [stateEval, coordL1, mul_add]
  have hmul : ∀ (k : ℤ) (z : ℂ), (q * ((k : ℂ) * z)).im = (k : ℝ) * (q * z).im := fun k z => by
    rw [show q * ((k : ℂ) * z) = ((k : ℝ) : ℂ) * (q * z) by push_cast; ring, Complex.im_ofReal_mul]
  have hm0 : (q * (a0 : ℂ)).im = (a0 : ℝ) * (q * 1).im := by simpa only [mul_one] using hmul a0 1
  simp only [Complex.add_im, hmul, hm0, add_div, mul_div_assoc]

private theorem coordL2_stateEval (q : ℂ) (s : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :
    coordL2 q (stateEval q s) =
      let (a0, a1, a2, a3, a4, a5) := s
      (a0 : ℝ) * coordL1 q q + (a1 : ℝ) * coordL1 q (q ^ 2) + (a2 : ℝ) * coordL1 q (q ^ 3) +
        (a3 : ℝ) * coordL1 q (q ^ 4) + (a4 : ℝ) * coordL1 q (q ^ 5) +
        (a5 : ℝ) * coordL1 q (q ^ 6) := by
  rcases s with ⟨a0, a1, a2, a3, a4, a5⟩
  simp only [stateEval, coordL1, coordL2, mul_add]
  have hmul : ∀ (k : ℤ) (z : ℂ), (q ^ 2 * ((k : ℂ) * z)).im =
      (k : ℝ) * (q * (q * z)).im := fun k z => by
    rw [show q ^ 2 * ((k : ℂ) * z) = ((k : ℝ) : ℂ) * (q * (q * z)) by push_cast; ring,
      Complex.im_ofReal_mul]
  have hm0 : (q ^ 2 * (a0 : ℂ)).im = (a0 : ℝ) * (q * q).im := by
    simpa only [mul_one] using hmul a0 1
  have hp : ∀ k : ℕ, q * (q * q ^ k) = q * q ^ (k + 1) := fun k => by rw [pow_succ']
  simp only [Complex.add_im, hmul, hm0, hp, show q * (q * q) = q * q ^ 2 by ring,
    add_div, mul_div_assoc]

private theorem witness_basis_coords {q : ℂ} (hq : IsWitnessRoot q) :
    coordL1 q 1 = 1 ∧
    40042 / 100000 < coordL1 q q ∧ coordL1 q q < 40044 / 100000 ∧
    -194232 / 100000 < coordL1 q (q ^ 2) ∧ coordL1 q (q ^ 2) < -194226 / 100000 ∧
    -161977 / 100000 < coordL1 q (q ^ 3) ∧ coordL1 q (q ^ 3) < -161966 / 100000 ∧
    343522 / 100000 < coordL1 q (q ^ 4) ∧ coordL1 q (q ^ 4) < 343547 / 100000 ∧
    478108 / 100000 < coordL1 q (q ^ 5) ∧ coordL1 q (q ^ 5) < 478150 / 100000 ∧
    -530912 / 100000 < coordL1 q (q ^ 6) ∧ coordL1 q (q ^ 6) < -530827 / 100000 ∧
    6181 / 10000 < (3 / 2 - |q.re|) / ‖q‖ ^ 2 ∧
    (3 / 2 - |q.re|) / ‖q‖ ^ 2 < 6182 / 10000 := by
  obtain ⟨_, hqx1, hqx2, hqy1, _, hmq2_lo, hmq2_hi, _, _⟩ := witnessRoot_ball hq
  have hqy : q.im ≠ 0 := by linarith only [hqy1]
  have hrec : ∀ k : ℕ, coordL1 q (q ^ (k + 2)) =
      2 * q.re * coordL1 q (q ^ (k + 1)) - ‖q‖ ^ 2 * coordL1 q (q ^ k) := by
    intro k
    rcases coord_step hqy (q ^ k) 0 with ⟨hs1, hs2⟩
    simp only [Complex.ofReal_zero, sub_zero, ← pow_succ'] at hs1 hs2
    have hl2 : coordL1 q (q ^ (k + 2)) = coordL2 q (q ^ (k + 1)) := by
      simp only [coordL1, coordL2]
      rw [show q * q ^ (k + 2) = q ^ 2 * q ^ (k + 1) by ring]
    rw [hl2, hs2]
  have hL1 : coordL1 q 1 = 1 := by simp [coordL1, div_self hqy]
  have hL2 : coordL1 q q = 2 * q.re := by
    simp only [coordL1, Complex.mul_im]
    rw [show q.re * q.im + q.im * q.re = 2 * q.re * q.im by ring, mul_div_cancel_right₀ _ hqy]
  have hL2a : (40042 / 100000 : ℝ) < coordL1 q q := by rw [hL2]; linarith only [hqx1]
  have hL2b : coordL1 q q < 40044 / 100000 := by rw [hL2]; linarith only [hqx2]
  have hL3eq := hrec 0; simp only [pow_zero, zero_add, pow_one] at hL3eq
  have hL3a : (-194232 / 100000 : ℝ) < coordL1 q (q ^ 2) := by
    rw [hL3eq, hL1]; nlinarith only [hqx1, hL2a, hmq2_hi]
  have hL3b : coordL1 q (q ^ 2) < -194226 / 100000 := by
    rw [hL3eq, hL1]; nlinarith only [hq.2.1, hqx2, hL2b, hmq2_lo]
  have hL4eq := hrec 1; simp only [pow_one] at hL4eq
  have hL4a : (-161977 / 100000 : ℝ) < coordL1 q (q ^ 3) := by
    have hp : 2 * (200218 / 1000000 : ℝ) * (-194232 / 100000) < 2 * q.re * coordL1 q (q ^ 2) := by
      nlinarith only [hq.2.1, hqx2, hL3a, hL3b]
    have hm : ‖q‖ ^ 2 * coordL1 q q < (210265 / 100000 : ℝ) * (40044 / 100000) := by
      nlinarith only [hmq2_lo, hmq2_hi, hL2b]
    rw [hL4eq]; linarith only [hp, hm]
  have hL4b : coordL1 q (q ^ 3) < -161966 / 100000 := by
    rw [hL4eq]; nlinarith only [hqx1, hL3b, hmq2_lo, hL2a]
  have hL5eq := hrec 2
  have hL5a : (343522 / 100000 : ℝ) < coordL1 q (q ^ 4) := by
    have hp : 2 * (200218 / 1000000 : ℝ) * (-161977 / 100000) < 2 * q.re * coordL1 q (q ^ 3) := by
      nlinarith only [hq.2.1, hqx2, hL4a, hL4b]
    have hm : (210262 / 100000 : ℝ) * (194226 / 100000) < -‖q‖ ^ 2 * coordL1 q (q ^ 2) := by
      nlinarith only [hmq2_lo, hL3b]
    rw [hL5eq]; linarith only [hp, hm]
  have hL5b : coordL1 q (q ^ 4) < 343547 / 100000 := by
    rw [hL5eq]; nlinarith only [hqx1, hL4b, hmq2_hi, hL3a]
  have hL6eq := hrec 3
  have hL6a : (478108 / 100000 : ℝ) < coordL1 q (q ^ 5) := by
    rw [hL6eq]; nlinarith only [hqx1, hL5a, hmq2_lo, hL4b]
  have hL6b : coordL1 q (q ^ 5) < 478150 / 100000 := by
    have hp : 2 * q.re * coordL1 q (q ^ 4) < 2 * (200218 / 1000000 : ℝ) * (343547 / 100000) := by
      nlinarith only [hq.2.1, hqx2, hL5b]
    have hm : -‖q‖ ^ 2 * coordL1 q (q ^ 3) < (210265 / 100000 : ℝ) * (161977 / 100000) := by
      nlinarith only [hmq2_lo, hmq2_hi, hL4a, hL4b]
    rw [hL6eq]; linarith only [hp, hm]
  have hL7eq := hrec 4
  have hL7a : (-530912 / 100000 : ℝ) < coordL1 q (q ^ 6) := by
    rw [hL7eq]; nlinarith only [hqx1, hL6a, hmq2_hi, hL5b]
  have hL7b : coordL1 q (q ^ 6) < -530827 / 100000 := by
    have hp : 2 * q.re * coordL1 q (q ^ 5) < 2 * (200218 / 1000000 : ℝ) * (478150 / 100000) := by
      nlinarith only [hq.2.1, hqx2, hL6b]
    have hm : ‖q‖ ^ 2 * coordL1 q (q ^ 4) > (210262 / 100000 : ℝ) * (343522 / 100000) := by
      nlinarith only [hmq2_lo, hL5a]
    rw [hL7eq]; linarith only [hp, hm]
  have hq2p : 0 < ‖q‖ ^ 2 := by linarith only [hmq2_lo]
  have hVa : (6181 / 10000 : ℝ) < (3 / 2 - |q.re|) / ‖q‖ ^ 2 := by
    rw [abs_of_pos hq.2.1, lt_div_iff₀ hq2p]; linarith only [hqx2, hmq2_hi]
  have hVb : (3 / 2 - |q.re|) / ‖q‖ ^ 2 < 6182 / 10000 := by
    rw [abs_of_pos hq.2.1, div_lt_iff₀ hq2p]; linarith only [hqx1, hmq2_lo]
  exact ⟨hL1, hL2a, hL2b, hL3a, hL3b, hL4a, hL4b, hL5a, hL5b, hL6a, hL6b, hL7a, hL7b, hVa, hVb⟩

private def core21 : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(1, 0, 0, 0, 0, 0), (1, 1, 0, 0, 0, 0), (0, 1, 0, 0, 0, 0), (-1, 1, 0, 0, 0, 0),
   (1, 0, 1, 0, 0, 0), (1, -1, 1, 0, 0, 0), (1, 1, 0, 1, 0, 0), (0, 1, 0, 1, 0, 0),
   (-1, 1, 1, 0, 1, 0), (0, -1, 1, 1, 0, 1), (-1, -1, 1, 1, 0, 1), (-1, 0, -2, 0, -1, 0),
   (-1, -1, -2, 0, -1, 0), (1, -1, 0, -2, 0, -1), (1, -1, -1, -2, 0, -1),
   (0, -1, -1, -2, 0, -1), (-1, -1, -1, -2, 0, -1), (2, 1, 0, 1, 0, 0),
   (1, -1, 0, 0, 0, 0), (-1, 2, 1, 0, 1, 0), (-1, 1, -1, 0, 0, 0)]

/-- Exact 21-state forward-invariant escape partition and uniform trap separation `> 1/5` at the
witness root `q_*`: every forward iterate `T_{u, q_*}(1)` (`u ∈ {-1, 0, 1}^*`) stays outside the
canonical trap `Q(q_*)` by more than `1/5` in the `(ℓ_1, ℓ_2)` coordinates, hence
`q_* ∉ Theta_fin(2)`. -/
theorem witnessRoot_trap_separation_and_not_captured (q : ℂ) (hq : IsWitnessRoot q) :
    (∀ u : List ℤ, (∀ d ∈ u, d ∈ diffDigits 2) →
      1 / 5 < max (|coordL1 q (invBranchWord q u 1)| - (3 / 2 - |q.re|) / ‖q‖ ^ 2)
        (|coordL2 q (invBranchWord q u 1)| - 3 / 2)) ∧
    q ∉ capturedSet 2 := by
  obtain ⟨_, _, hqx2, hqy1, _, hmq2_lo, _, _, _⟩ := witnessRoot_ball hq
  obtain ⟨b1, b2a, b2b, b3a, b3b, b4a, b4b, b5a, b5b, b6a, b6b, b7a, b7b, _, hVb⟩ :=
    witness_basis_coords hq
  have hqy : q.im ≠ 0 := by linarith only [hqy1]
  let Esc : ℂ → Prop := fun w => 3 / 2 ≤ |coordL1 q w| ∨ 5 / 2 ≤ |coordL2 q w|
  have hesc_inv : ∀ w : ℂ, Esc w → ∀ e ∈ diffDigits 2, Esc (q * w - (e : ℂ)) := by
    intro w hw e he
    have hinv : (3 / 2 : ℝ) + ((2 : ℝ) - 1) ≤ (‖q‖ ^ 2 - 2 * |q.re|) * (3 / 2) := by
      rw [abs_of_pos hq.2.1]; linarith only [hmq2_lo, hqx2]
    have hw' : 3 / 2 ≤ |coordL1 q w| ∨ 3 / 2 + ((2 : ℕ) - 1 : ℝ) ≤ |coordL2 q w| := by
      simpa only [Esc, (show (3 / 2 : ℝ) + ((2 : ℕ) - 1 : ℝ) = 5 / 2 by norm_num)] using hw
    simpa only [Esc, (show (3 / 2 : ℝ) + ((2 : ℕ) - 1 : ℝ) = 5 / 2 by norm_num)] using
      @escape_region_invariant 2 q hqy (3 / 2) (by norm_num) hinv w hw' (e : ℤ) he
  have hS_gap : ∀ s ∈ core21,
      8182 / 10000 < |coordL1 q (stateEval q s)| ∨ 17 / 10 < |coordL2 q (stateEval q s)| := by
    intro s hs
    have h1p : ∀ s' : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ, 8182 / 10000 < coordL1 q (stateEval q s') →
        8182 / 10000 < |coordL1 q (stateEval q s')| := fun _ h => lt_of_lt_of_le h (le_abs_self _)
    have h1n : ∀ s' : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ, coordL1 q (stateEval q s') < -8182 / 10000 →
        8182 / 10000 < |coordL1 q (stateEval q s')| := fun _ h =>
      lt_of_lt_of_le (by linarith only [h]) (neg_le_abs _)
    have h2p : ∀ s' : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ, 17 / 10 < coordL2 q (stateEval q s') →
        17 / 10 < |coordL2 q (stateEval q s')| := fun _ h => lt_of_lt_of_le h (le_abs_self _)
    have h2n : ∀ s' : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ, coordL2 q (stateEval q s') < -17 / 10 →
        17 / 10 < |coordL2 q (stateEval q s')| := fun _ h =>
      lt_of_lt_of_le (by linarith only [h]) (neg_le_abs _)
    simp only [core21, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; refine h1p _ ?_; rw [coordL1_stateEval]; push_cast; linarith only [b1]
    · left; refine h1p _ ?_; rw [coordL1_stateEval]; push_cast; linarith only [b1, b2a]
    · right; refine h2n _ ?_; rw [coordL2_stateEval]; push_cast; linarith only [b3b]
    · right; refine h2n _ ?_; rw [coordL2_stateEval]; push_cast; linarith only [b2a, b3b]
    · left; refine h1n _ ?_; rw [coordL1_stateEval]; push_cast; linarith only [b1, b3b]
    · left; refine h1n _ ?_; rw [coordL1_stateEval]; push_cast; linarith only [b1, b2a, b3b]
    · right; refine h2p _ ?_; rw [coordL2_stateEval]; push_cast; linarith only [b2a, b3a, b5a]
    · left; refine h1n _ ?_; rw [coordL1_stateEval]; push_cast; linarith only [b2b, b4b]
    · left; refine h1p _ ?_; rw [coordL1_stateEval]; push_cast; linarith only [b1, b2a, b3a, b5a]
    · left; refine h1p _ ?_; rw [coordL1_stateEval]; push_cast; linarith only [b2b, b3a, b4a, b6a]
    · right; refine h2n _ ?_; rw [coordL2_stateEval]; push_cast
      linarith only [b2a, b3a, b4b, b5b, b7b]
    · right; refine h2n _ ?_; rw [coordL2_stateEval]; push_cast; linarith only [b2a, b4a, b6a]
    · left; refine h1n _ ?_; rw [coordL1_stateEval]; push_cast; linarith only [b1, b2a, b3a, b5a]
    · left; refine h1n _ ?_; rw [coordL1_stateEval]; push_cast; linarith only [b1, b2a, b4a, b6a]
    · left; refine h1p _ ?_; rw [coordL1_stateEval]; push_cast
      linarith only [b1, b2b, b3b, b4b, b6b]
    · right; refine h2p _ ?_; rw [coordL2_stateEval]; push_cast
      linarith only [b3b, b4b, b5b, b7b]
    · left; refine h1n _ ?_; rw [coordL1_stateEval]; push_cast
      linarith only [b1, b2a, b3a, b4a, b6a]
    · right; refine h2p _ ?_; rw [coordL2_stateEval]; push_cast; linarith only [b2a, b3a, b5a]
    · right; refine h2p _ ?_; rw [coordL2_stateEval]; push_cast; linarith only [b2a, b3b]
    · left; refine h1p _ ?_; rw [coordL1_stateEval]; push_cast; linarith only [b1, b2a, b3a, b5a]
    · left; refine h1p _ ?_; rw [coordL1_stateEval]; push_cast; linarith only [b1, b2a, b3b]
  have hS_step : ∀ s ∈ core21, ∀ e : ℤ, (e = -1 ∨ e = 0 ∨ e = 1) →
      stateStep s e ∈ core21 ∨ Esc (stateEval q (stateStep s e)) := by
    have e1p : ∀ t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ, 3 / 2 ≤ coordL1 q (stateEval q t) →
        Esc (stateEval q t) := fun _ h => Or.inl (h.trans (le_abs_self _))
    have e1n : ∀ t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ, coordL1 q (stateEval q t) ≤ -3 / 2 →
        Esc (stateEval q t) := fun _ h => Or.inl ((by linarith only [h] : (3 / 2 : ℝ) ≤ _).trans
          (neg_le_abs _))
    have e2p : ∀ t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ, 5 / 2 ≤ coordL2 q (stateEval q t) →
        Esc (stateEval q t) := fun _ h => Or.inr (h.trans (le_abs_self _))
    have e2n : ∀ t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ, coordL2 q (stateEval q t) ≤ -5 / 2 →
        Esc (stateEval q t) := fun _ h => Or.inr ((by linarith only [h] : (5 / 2 : ℝ) ≤ _).trans
          (neg_le_abs _))
    have hmem : ∀ t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ, t ∈ core21 →
        t ∈ core21 ∨ Esc (stateEval q t) := fun _ h => Or.inl h
    intro s hs e he
    simp only [core21, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases he with rfl | rfl | rfl
    -- s0
    · exact Or.inl (by simp [stateStep, core21])
    · exact Or.inl (by simp [stateStep, core21])
    · exact Or.inl (by simp [stateStep, core21])
    -- s1: U-2, U-1, U-1
    · right; refine e2n _ ?_; rw [coordL2_stateEval]; simp only [stateStep]; push_cast
      linarith only [b2b, b3b, b4b]
    · right; refine e1n _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b2b, b3b]
    · right; refine e1n _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b2b, b3b]
    -- s2: S4, U-1, U-1
    · exact Or.inl (by simp [stateStep, core21])
    · right; refine e1n _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b3b]
    · right; refine e1n _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b3b]
    -- s3: S5, U-1, U-1
    · exact Or.inl (by simp [stateStep, core21])
    · right; refine e1n _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b2a, b3b]
    · right; refine e1n _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b2a, b3b]
    -- s4: S6, S7, U-1
    · exact Or.inl (by simp [stateStep, core21])
    · exact Or.inl (by simp [stateStep, core21])
    · right; refine e1n _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b2b, b4b]
    -- s5: U+1, U+2, U+2
    · right; refine e1p _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b2a, b3b, b4a]
    · right; refine e2p _ ?_; rw [coordL2_stateEval]; simp only [stateStep]; push_cast
      linarith only [b3a, b4b, b5a]
    · right; refine e2p _ ?_; rw [coordL2_stateEval]; simp only [stateStep]; push_cast
      linarith only [b2b, b3a, b4b, b5a]
    -- s6: U+1, U+1, S8
    · right; refine e1p _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b2a, b3a, b5a]
    · right; refine e1p _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b2a, b3a, b5a]
    · exact Or.inl (by simp [stateStep, core21])
    -- s7: U+1, U+2, U+2
    · right; refine e1p _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b3a, b5a]
    · right; refine e2p _ ?_; rw [coordL2_stateEval]; simp only [stateStep]; push_cast
      linarith only [b4a, b6a]
    · right; refine e2p _ ?_; rw [coordL2_stateEval]; simp only [stateStep]; push_cast
      linarith only [b2b, b4a, b6a]
    -- s8: U+1, S9, S10
    · right; refine e1p _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b2b, b3a, b4a, b6a]
    · exact Or.inl (by simp [stateStep, core21])
    · exact Or.inl (by simp [stateStep, core21])
    -- s9: S11, U-1, U-1
    · exact Or.inl (by simp [stateStep, core21])
    · right; refine e1n _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b3a, b5a]
    · right; refine e1n _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b3a, b5a]
    -- s10: S12, U-1, U-1
    · exact Or.inl (by simp [stateStep, core21])
    · right; refine e1n _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b2a, b3a, b5a]
    · right; refine e1n _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b2a, b3a, b5a]
    -- s11: S13, U-1, U-1
    · exact Or.inl (by simp [stateStep, core21])
    · right; refine e1n _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b2a, b4a, b6a]
    · right; refine e1n _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b2a, b4a, b6a]
    -- s12: S14, S15, S16
    · exact Or.inl (by simp [stateStep, core21])
    · exact Or.inl (by simp [stateStep, core21])
    · exact Or.inl (by simp [stateStep, core21])
    -- s13: U+1, S17, S6
    · right; refine e1p _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b2a, b4a]
    · exact Or.inl (by simp [stateStep, core21])
    · exact Or.inl (by simp [stateStep, core21])
    -- s14: U+1, U+1, S1
    · right; refine e1p _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b2a]
    · right; refine e1p _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b2a]
    · exact Or.inl (by simp [stateStep, core21])
    -- s15: U+1, U+1, S0
    · right; refine e1p _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1]
    · right; refine e1p _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1]
    · exact Or.inl (by simp [stateStep, core21])
    -- s16: U+1, U+1, S18
    · right; refine e1p _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b2b]
    · right; refine e1p _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b2b]
    · exact Or.inl (by simp [stateStep, core21])
    -- s17: U+1, U+1, S19
    · right; refine e1p _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b2a, b3a, b5a]
    · right; refine e1p _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b2a, b3a, b5a]
    · exact Or.inl (by simp [stateStep, core21])
    -- s18: U+1, U+1, S20
    · right; refine e1p _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b2a, b3b]
    · right; refine e1p _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b2a, b3b]
    · exact Or.inl (by simp [stateStep, core21])
    -- s19: U-2, U-2, U-1
    · right; refine e2n _ ?_; rw [coordL2_stateEval]; simp only [stateStep]; push_cast
      linarith only [b2b, b3a, b4b, b5b, b7b]
    · right; refine e2n _ ?_; rw [coordL2_stateEval]; simp only [stateStep]; push_cast
      linarith only [b3a, b4b, b5b, b7b]
    · right; refine e1n _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b2a, b3b, b4b, b6b]
    -- s20: U-2, U-2, U-1
    · right; refine e2n _ ?_; rw [coordL2_stateEval]; simp only [stateStep]; push_cast
      linarith only [b2b, b3a, b4b, b5a]
    · right; refine e2n _ ?_; rw [coordL2_stateEval]; simp only [stateStep]; push_cast
      linarith only [b3a, b4b, b5a]
    · right; refine e1n _ ?_; rw [coordL1_stateEval]; simp only [stateStep]; push_cast
      linarith only [b1, b2a, b3b, b4a]
  have horb : ∀ u : List ℤ, (∀ d ∈ u, d ∈ diffDigits 2) →
      (∃ s ∈ core21, invBranchWord q u 1 = stateEval q s) ∨ Esc (invBranchWord q u 1) := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
        intro _
        exact Or.inl ⟨(1, 0, 0, 0, 0, 0), by simp [core21], by simp [invBranchWord, stateEval]⟩
    | append_singleton p e ih =>
        intro hu
        have hp := ih (fun d hd => hu d (List.mem_append_left [e] hd))
        have he : e ∈ diffDigits 2 := hu e (List.mem_append_right p (List.mem_singleton.mpr rfl))
        rw [invBranchWord_append]
        simp only [invBranchWord_singleton]
        rcases hp with ⟨s, hs, heq⟩ | hesc
        · rw [heq, ← stateStep_eval hq.1 s e]
          have he3 : e = -1 ∨ e = 0 ∨ e = 1 := by
            change |e| ≤ (2 : ℤ) - 1 at he; rw [abs_le] at he; omega
          rcases hS_step s hs e he3 with hmem | hesc
          · exact Or.inl ⟨stateStep s e, hmem, rfl⟩
          · exact Or.inr hesc
        · exact Or.inr (hesc_inv _ hesc e he)
  have hsep : ∀ u : List ℤ, (∀ d ∈ u, d ∈ diffDigits 2) →
      1 / 5 < max (|coordL1 q (invBranchWord q u 1)| - (3 / 2 - |q.re|) / ‖q‖ ^ 2)
        (|coordL2 q (invBranchWord q u 1)| - 3 / 2) := by
    intro u hu
    rw [lt_max_iff]
    rcases horb u hu with ⟨s, hs, heq⟩ | hesc
    · rw [heq]
      rcases hS_gap s hs with h1 | h2
      · left; linarith only [h1, hVb]
      · right; linarith only [h2]
    · rcases hesc with h1 | h2
      · left; linarith only [h1, hVb]
      · right; linarith only [h2]
  refine ⟨hsep, ?_⟩
  rintro ⟨k, hk⟩
  rcases (isCapturedAtDepth_norm_iff (by norm_num) q k).mp hk with ⟨_, _, u, _, hu, hw⟩
  rcases lt_max_iff.mp (hsep u hu) with h1 | h2
  · have hw1 : |coordL1 q (invBranchWord q u 1)| < (3 / 2 - |q.re|) / ‖q‖ ^ 2 := by
      have := hw.2; norm_num at this; exact this
    linarith only [h1, hw1]
  · have hw2 : |coordL2 q (invBranchWord q u 1)| < 3 / 2 := by
      have := hw.1; norm_num at this; exact this
    linarith only [h2, hw2]

private def prefW : List ℤ := [0, -1, -1, 1]
private def loopA : List ℤ := [0, -1, -1, 1, 1]
private def loopB : List ℤ := [1, -1, 0, 1, 0, -1, -1, 1]

private def coverFour : List (ℕ × List ℤ) :=
  [(2, [1, -1]), (0, [1, -1, 0, 1]), (1, [1, -1, 0]), (3, [])]

private theorem witness_bicycle_identities {q : ℂ} (hq : IsWitnessRoot q) :
    let v : ℂ := invBranchWord q prefW 1
    v = q ^ 4 + q ^ 2 + q - 1 ∧
    invBranchWord q loopA v = v ∧
    invBranchWord q loopB v = v ∧
    invBranchDeriv q prefW 0 1 + invBranchDeriv q loopA 0 v / (q ^ 5 - 1) =
      q * (q ^ 2 - 1) * (6 * q ^ 5 + 8 * q ^ 3 + 3 * q ^ 2 + 2 * q) / (q ^ 5 - 1) ∧
    8 < ‖invBranchDeriv q prefW 0 1 + invBranchDeriv q loopA 0 v / (q ^ 5 - 1)‖ ∧
    ‖invBranchDeriv q prefW 0 1 + invBranchDeriv q loopA 0 v / (q ^ 5 - 1)‖ < 13 := by
  intro v
  have hf0 : q ^ 6 + 2 * q ^ 4 + q ^ 3 + q ^ 2 + 2 = 0 := by
    simpa only [aeval_witnessPoly] using hq.1
  have hv : v = q ^ 4 + q ^ 2 + q - 1 := by
    simp only [v, prefW, invBranchWord_cons, invBranchWord_nil]
    push_cast; ring
  have hA : invBranchWord q loopA v = v := by
    rw [hv]
    simp only [loopA, invBranchWord_cons, invBranchWord_nil]
    push_cast
    linear_combination q * (q ^ 2 - 1) * hf0
  have hB : invBranchWord q loopB v = v := by
    rw [hv]
    simp only [loopB, invBranchWord_cons, invBranchWord_nil]
    push_cast
    linear_combination q ^ 4 * (q ^ 2 - 1) * hf0
  obtain ⟨_, hqx1, hqx2, hqy1, hqy2, hmq2_lo, hmq2_hi, hmq_lo, hmq_hi⟩ := witnessRoot_ball hq
  have hq5_lo : (54 / 10 : ℝ) < ‖q ^ 5 - 1‖ := by
    have h1 : ‖q‖ ^ 5 - 1 ≤ ‖q ^ 5 - 1‖ := by
      have := norm_sub_norm_le (q ^ 5) (1 : ℂ)
      simpa only [norm_pow, norm_one] using this
    have h2 : (64 / 10 : ℝ) < ‖q‖ ^ 5 := by
      have : (145 / 100 : ℝ) ^ 5 < ‖q‖ ^ 5 :=
        pow_lt_pow_left₀ (by linarith only [hmq_lo]) (by norm_num) (by norm_num)
      linarith only [this]
    linarith only [h1, h2]
  have hq5_hi : ‖q ^ 5 - 1‖ < 75 / 10 := by
    have h1 : ‖q ^ 5 - 1‖ ≤ ‖q‖ ^ 5 + 1 :=
      (norm_sub_le _ _).trans (by simp [norm_pow])
    have h2 : ‖q‖ ^ 5 < (1451 / 1000 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ (by linarith only [hmq_hi]) (norm_nonneg q) (by norm_num)
    linarith only [h1, h2]
  have hq5_ne : q ^ 5 - 1 ≠ 0 := fun h => by
    rw [h, norm_zero] at hq5_lo; linarith only [hq5_lo]
  have hα_eq : invBranchDeriv q prefW 0 1 + invBranchDeriv q loopA 0 v / (q ^ 5 - 1) =
      q * (q ^ 2 - 1) * (6 * q ^ 5 + 8 * q ^ 3 + 3 * q ^ 2 + 2 * q) / (q ^ 5 - 1) := by
    rw [add_div' _ _ _ hq5_ne]
    congr 1
    rw [hv]
    simp only [prefW, loopA, invBranchDeriv, List.foldl_cons, List.foldl_nil]
    push_cast
    linear_combination (3 * q ^ 2 - 1) * hf0
  have hq2m1_lo : (3 : ℝ) < ‖q ^ 2 - 1‖ := by
    have h1 : -(q ^ 2 - 1).re ≤ ‖q ^ 2 - 1‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have h2 : (q ^ 2 - 1).re = q.re ^ 2 - q.im ^ 2 - 1 := by simp [sq]
    nlinarith only [h1, h2, hq.2.1, hqx2, hqy1]
  have hq2m1_hi : ‖q ^ 2 - 1‖ < 311 / 100 := by
    have h1 : ‖q ^ 2 - 1‖ ≤ ‖q‖ ^ 2 + 1 := (norm_sub_le _ _).trans (by simp [norm_pow])
    linarith only [h1, hmq2_hi]
  set df : ℂ := 6 * q ^ 5 + 8 * q ^ 3 + 3 * q ^ 2 + 2 * q
  have hdf : (149 / 10 : ℝ) < ‖df‖ ∧ ‖df‖ < 15 := by
    -- Use `z0 = (200216/1000000, 1436157/1000000)` and `‖q - z0‖ < 2e-6`:
    let z0 : ℂ := ⟨200216 / 1000000, 1436157 / 1000000⟩
    set d0 : ℂ := 6 * z0 ^ 5 + 8 * z0 ^ 3 + 3 * z0 ^ 2 + 2 * z0
    have hd0_sq : (1493 / 100 : ℝ) ^ 2 < ‖d0‖ ^ 2 ∧ ‖d0‖ ^ 2 < (1494 / 100 : ℝ) ^ 2 := by
      have hde : ∀ a b : ℝ,
          ‖6 * (⟨a, b⟩ : ℂ) ^ 5 + 8 * (⟨a, b⟩ : ℂ) ^ 3 +
            3 * (⟨a, b⟩ : ℂ) ^ 2 + 2 * (⟨a, b⟩ : ℂ)‖ ^ 2 =
          let r := a ^ 2 - b ^ 2; let s := 2 * a * b
          let r3 := a * r - b * s; let s3 := a * s + b * r
          (6 * (r * r3 - s * s3) + 8 * r3 + 3 * r + 2 * a) ^ 2 +
          (6 * (r * s3 + s * r3) + 8 * s3 + 3 * s + 2 * b) ^ 2 := fun a b => by
        rw [Complex.sq_norm]; simp only [Complex.normSq_apply, pow_succ, pow_zero, Complex.add_re,
          Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
          Complex.re_ofNat, Complex.im_ofNat]; ring
      dsimp only [d0, z0]; rw [hde]; norm_num
    have hd0_lo : (1493 / 100 : ℝ) < ‖d0‖ :=
      lt_of_pow_lt_pow_left₀ 2 (norm_nonneg d0) hd0_sq.1
    have hd0_hi : ‖d0‖ < 1494 / 100 :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) hd0_sq.2
    have hqz : ‖q - z0‖ < 2 / 1000000 := (witnessRoot_ball hq).1
    have hpow_diff : ∀ k : ℕ, k ≤ 5 → ‖q ^ k - z0 ^ k‖ ≤ (k : ℝ) * (3 / 2) ^ 4 * ‖q - z0‖ := by
      intro k hk
      have hq32 : ‖q‖ ≤ 3 / 2 := by linarith only [hmq_hi]
      have hz32 : ‖z0‖ ≤ 3 / 2 := by
        have : ‖z0‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
          simp only [z0, Complex.sq_norm, Complex.normSq_apply]; norm_num
        exact le_of_not_gt (fun hgt => by nlinarith only [this, hgt])
      induction k with
      | zero => simp
      | succ k ih =>
          have ih' := ih (by omega)
          have hid : q ^ (k + 1) - z0 ^ (k + 1) = q * (q ^ k - z0 ^ k) + (q - z0) * z0 ^ k := by
            simp only [pow_succ']; ring
          rw [hid]
          have h1 : ‖q * (q ^ k - z0 ^ k) + (q - z0) * z0 ^ k‖ ≤
              ‖q‖ * ‖q ^ k - z0 ^ k‖ + ‖q - z0‖ * ‖z0‖ ^ k := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
              simp only [norm_mul, norm_pow, le_rfl]
          have hzk : ‖z0‖ ^ k ≤ (3 / 2 : ℝ) ^ 4 :=
            (pow_le_pow_left₀ (norm_nonneg z0) hz32 k).trans
              (pow_le_pow_right₀ (by norm_num) (by omega))
          by_cases hk0 : k = 0
          · subst hk0
            have h0 : ‖q * (q ^ 0 - z0 ^ 0) + (q - z0) * z0 ^ 0‖ = ‖q - z0‖ := by simp
            rw [h0]; push_cast; linarith only [norm_nonneg (q - z0)]
          · have h2 := mul_le_mul hq32 ih' (norm_nonneg _) (by norm_num)
            have h3 := mul_le_mul_of_nonneg_left hzk (norm_nonneg (q - z0))
            clear ih'
            have hk_le : k ≤ 4 := by omega
            have htight : ∀ m : ℕ, m ≤ 5 →
                ‖q ^ m - z0 ^ m‖ ≤ (m : ℝ) * (3 / 2) ^ (m - 1) * ‖q - z0‖ := by
              intro m
              induction m with
              | zero => intro _; simp
              | succ m ihm =>
                  intro hm
                  by_cases hm0 : m = 0
                  · subst hm0; simp
                  · have hp := ihm (by omega)
                    have hid2 : q ^ (m + 1) - z0 ^ (m + 1) =
                        q * (q ^ m - z0 ^ m) + (q - z0) * z0 ^ m := by
                      simp only [pow_succ']; ring
                    rw [hid2]
                    have ht := (norm_add_le (q * (q ^ m - z0 ^ m)) ((q - z0) * z0 ^ m)).trans
                      (by simp only [norm_mul, norm_pow]; exact le_rfl)
                    have ha := mul_le_mul hq32 hp (norm_nonneg _) (by norm_num)
                    have hb : ‖q - z0‖ * ‖z0‖ ^ m ≤ (3 / 2 : ℝ) ^ m * ‖q - z0‖ := by
                      rw [mul_comm]; exact mul_le_mul_of_nonneg_right
                        (pow_le_pow_left₀ (norm_nonneg _) hz32 m) (norm_nonneg _)
                    have hpw : (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m - 1) = (3 / 2 : ℝ) ^ m := by
                      rw [← pow_succ']; congr 1; omega
                    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
                    have hid3 : (3 / 2 : ℝ) * ((m : ℝ) * (3 / 2) ^ (m - 1) * ‖q - z0‖) +
                        ‖q - z0‖ * (3 / 2) ^ m = ((m : ℝ) + 1) * (3 / 2) ^ m * ‖q - z0‖ := by
                      calc (3 / 2 : ℝ) * ((m : ℝ) * (3 / 2) ^ (m - 1) * ‖q - z0‖) +
                            ‖q - z0‖ * (3 / 2) ^ m
                          = (m : ℝ) * ((3 / 2) * (3 / 2) ^ (m - 1)) * ‖q - z0‖ +
                            ‖q - z0‖ * (3 / 2) ^ m := by ring
                        _ = ((m : ℝ) + 1) * (3 / 2) ^ m * ‖q - z0‖ := by rw [hpw]; ring
                    linarith only [ht, ha, hb, hid3]
            have hgot := htight (k + 1) hk
            simp only [Nat.add_sub_cancel] at hgot
            rw [← hid]
            refine hgot.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk_le)
                (Nat.cast_nonneg _)) (norm_nonneg _))
    have hdiff : ‖df - d0‖ < 1 / 100 := by
      have hid : df - d0 = 6 * (q ^ 5 - z0 ^ 5) + 8 * (q ^ 3 - z0 ^ 3) +
          3 * (q ^ 2 - z0 ^ 2) + 2 * (q - z0) := by simp only [df, d0]; ring
      rw [hid]
      have t1 := norm_add_le (6 * (q ^ 5 - z0 ^ 5) + 8 * (q ^ 3 - z0 ^ 3) +
        3 * (q ^ 2 - z0 ^ 2)) (2 * (q - z0))
      have t2 := norm_add_le (6 * (q ^ 5 - z0 ^ 5) + 8 * (q ^ 3 - z0 ^ 3))
        (3 * (q ^ 2 - z0 ^ 2))
      have t3 := norm_add_le (6 * (q ^ 5 - z0 ^ 5)) (8 * (q ^ 3 - z0 ^ 3))
      simp only [norm_mul, Complex.norm_ofNat] at t1 t2 t3
      have p5 := hpow_diff 5 (by norm_num)
      have p3 := hpow_diff 3 (by norm_num)
      have p2 := hpow_diff 2 (by norm_num)
      push_cast at p5 p3 p2
      linarith only [t1, t2, t3, p5, p3, p2, hqz]
    have hd1 := norm_sub_norm_le d0 df
    rw [norm_sub_rev] at hd1
    have hd2 := norm_sub_norm_le df d0
    exact ⟨by linarith only [hd0_lo, hd1, hdiff], by linarith only [hd0_hi, hd2, hdiff]⟩
  refine ⟨hv, hA, hB, hα_eq, ?_, ?_⟩
  · rw [hα_eq, norm_div, norm_mul, norm_mul, lt_div_iff₀ (by linarith only [hq5_lo])]
    have hnum : (145 / 100 : ℝ) * 3 * (149 / 10) < ‖q‖ * ‖q ^ 2 - 1‖ * ‖df‖ := by
      have h12 : (145 / 100 : ℝ) * 3 < ‖q‖ * ‖q ^ 2 - 1‖ := by
        nlinarith only [hmq_lo, hq2m1_lo]
      nlinarith only [h12, hdf.1]
    linarith only [hnum, hq5_hi]
  · rw [hα_eq, norm_div, norm_mul, norm_mul, div_lt_iff₀ (by linarith only [hq5_lo])]
    have hnum : ‖q‖ * ‖q ^ 2 - 1‖ * ‖df‖ < (1451 / 1000 : ℝ) * (311 / 100) * 15 := by
      have h12 : ‖q‖ * ‖q ^ 2 - 1‖ < (1451 / 1000 : ℝ) * (311 / 100) := by
        nlinarith only [hmq_hi, hq2m1_hi, norm_nonneg q, norm_nonneg (q ^ 2 - 1)]
      nlinarith only [h12, hdf.2, norm_nonneg df,
        mul_nonneg (norm_nonneg q) (norm_nonneg (q ^ 2 - 1))]
    linarith only [hnum, hq5_lo]

private theorem witness_annulus_cover {q : ℂ} (hq : IsWitnessRoot q) (ξ : ℂ)
    (hlo : 33 / 50 ≤ ‖ξ‖) (hhi : ‖ξ‖ ≤ 193 / 200) :
    ∃ p ∈ coverFour,
      |coordL2 q (invBranchWord q p.2 (invBranchWord q prefW 1) +
        q ^ (p.1 + p.2.length) * q⁻¹ ^ 4 * ξ)| < 3 / 2 - 1 / 20 ∧
      |coordL1 q (invBranchWord q p.2 (invBranchWord q prefW 1) +
        q ^ (p.1 + p.2.length) * q⁻¹ ^ 4 * ξ)| <
        (3 / 2 - |q.re|) / ‖q‖ ^ 2 - 1 / 20 := by
  obtain ⟨_, hqx1, hqx2, hqy1, _, hmq2_lo, hmq2_hi, _, _⟩ := witnessRoot_ball hq
  obtain ⟨b1, b2a, b2b, b3a, b3b, b4a, b4b, b5a, b5b, b6a, b6b, _, _, hVa, _⟩ :=
    witness_basis_coords hq
  have hqy : q.im ≠ 0 := by linarith only [hqy1]
  have hq0 : q ≠ 0 := fun h => hqy (by simp [h])
  have hadd1 : ∀ a b : ℂ, coordL1 q (a + b) = coordL1 q a + coordL1 q b := fun a b => by
    simp [coordL1, mul_add, add_div]
  have hadd2 : ∀ a b : ℂ, coordL2 q (a + b) = coordL2 q a + coordL2 q b := fun a b => by
    simp [coordL2, mul_add, add_div]
  set X : ℝ := coordL1 q ξ
  set Y : ℝ := coordL2 q ξ
  have hqinv : coordL2 q (q⁻¹ * ξ) = X ∧
      coordL1 q (q⁻¹ * ξ) = (2 * q.re * X - Y) / ‖q‖ ^ 2 := by
    rcases coord_step hqy (q⁻¹ * ξ) 0 with ⟨hs1, hs2⟩
    simp only [Complex.ofReal_zero, sub_zero, mul_inv_cancel_left₀ hq0] at hs1 hs2
    refine ⟨hs1.symm, ?_⟩
    have hq2p : ‖q‖ ^ 2 ≠ 0 := by linarith only [hmq2_lo]
    rw [eq_div_iff hq2p]
    linarith only [hs2]
  have hquad := coord_norm_sq hqy ξ
  have hQ_lo : (33 / 50 : ℝ) ^ 2 * (210262 / 100000) <
      ‖q‖ ^ 2 * X ^ 2 - 2 * q.re * X * Y + Y ^ 2 := by
    rw [← hquad]
    have h1 : (33 / 50 : ℝ) ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hlo 2
    nlinarith only [h1, hmq2_lo]
  have hQ_hi : ‖q‖ ^ 2 * X ^ 2 - 2 * q.re * X * Y + Y ^ 2 <
      (193 / 200 : ℝ) ^ 2 * (210265 / 100000) := by
    rw [← hquad]
    have h1 : ‖ξ‖ ^ 2 ≤ (193 / 200 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg ξ) hhi 2
    nlinarith only [h1, hmq2_hi]
  have hqy2 : ‖q‖ ^ 2 - q.re ^ 2 > 20625 / 10000 := by nlinarith only [hmq2_lo, hqx2, hq.2.1]
  have hX2 : X ^ 2 < (98 / 100 : ℝ) ^ 2 := by
    have hid : ‖q‖ ^ 2 * X ^ 2 - 2 * q.re * X * Y + Y ^ 2 =
        (‖q‖ ^ 2 - q.re ^ 2) * X ^ 2 + (Y - q.re * X) ^ 2 := by ring
    nlinarith only [hQ_hi, hid, hqy2, sq_nonneg (Y - q.re * X), sq_nonneg X]
  have hY2 : Y ^ 2 < (142 / 100 : ℝ) ^ 2 := by
    have hid : ‖q‖ ^ 2 * (‖q‖ ^ 2 * X ^ 2 - 2 * q.re * X * Y + Y ^ 2) =
        (‖q‖ ^ 2 - q.re ^ 2) * Y ^ 2 + (‖q‖ ^ 2 * X - q.re * Y) ^ 2 := by ring
    nlinarith only [hQ_hi, hid, hqy2, hmq2_hi, sq_nonneg (‖q‖ ^ 2 * X - q.re * Y), sq_nonneg Y]
  have hXabs : |X| < 98 / 100 := abs_lt.mpr
    ⟨by nlinarith only [hX2], by nlinarith only [hX2]⟩
  have hYabs : |Y| < 142 / 100 := abs_lt.mpr
    ⟨by nlinarith only [hY2], by nlinarith only [hY2]⟩
  rcases abs_lt.mp hXabs with ⟨hXn, hXp⟩
  rcases abs_lt.mp hYabs with ⟨hYn, hYp⟩
  set v : ℂ := invBranchWord q prefW 1
  have hv_st : v = stateEval q (-1, 1, 1, 0, 1, 0) := by
    change invBranchWord q prefW 1 = _
    rw [(witness_bicycle_identities hq).1]; simp only [stateEval]; push_cast; ring
  have hv1 : (8933 / 10000 : ℝ) < coordL1 q v ∧ coordL1 q v < 8937 / 10000 := by
    rw [hv_st, coordL1_stateEval]; push_cast
    exact ⟨by linarith only [b1, b2a, b3a, b5a], by linarith only [b1, b2b, b3b, b5b]⟩
  have hv2 : (8185 / 10000 : ℝ) < coordL2 q v ∧ coordL2 q v < 8192 / 10000 := by
    rw [hv_st, coordL2_stateEval]; push_cast
    exact ⟨by linarith only [b2b, b3a, b4a, b6a], by linarith only [b2a, b3b, b4b, b6b]⟩
  have hpow4 : q ^ 4 * q⁻¹ ^ 4 * ξ = ξ := by
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 4 hq0), one_mul]
  have hpow3 : q ^ 3 * q⁻¹ ^ 4 * ξ = q⁻¹ * ξ := by
    rw [inv_pow]; field_simp [hq0]
  have hV' : (5681 / 10000 : ℝ) < (3 / 2 - |q.re|) / ‖q‖ ^ 2 - 1 / 20 := by linarith only [hVa]
  by_cases hC1 : (384 / 1000 : ℝ) < X
  · refine ⟨(2, [1, -1]), by simp [coverFour], ?_, ?_⟩
    · have hw : invBranchWord q [1, -1] v = stateEval q (-1, -1, -2, 0, -1, 0) := by
        simp only [invBranchWord_cons, invBranchWord_nil]
        rw [hv_st,
          ← stateStep_eval hq.1, ← stateStep_eval hq.1]
        simp [stateStep]
      have hw2 : coordL2 q (invBranchWord q [1, -1] v) = 0 := by
        have hf0 : q ^ 6 + 2 * q ^ 4 + q ^ 3 + q ^ 2 + 2 = 0 := by
          simpa only [aeval_witnessPoly] using hq.1
        have : q ^ 2 * invBranchWord q [1, -1] v = (2 : ℂ) := by
          rw [hw]; simp only [stateEval]; push_cast; linear_combination -hf0
        simp [coordL2, this]
      simp only [List.length_cons, List.length_nil, (show 2 + (1 + 1) = 4 by norm_num),
        hpow4, hadd2, hw2, zero_add]
      linarith only [hYabs]
    · have hw : invBranchWord q [1, -1] v = stateEval q (-1, -1, -2, 0, -1, 0) := by
        simp only [invBranchWord_cons, invBranchWord_nil]
        rw [hv_st,
          ← stateStep_eval hq.1, ← stateStep_eval hq.1]
        simp [stateStep]
      have hw1 : (-9515 / 10000 : ℝ) < coordL1 q (invBranchWord q [1, -1] v) ∧
          coordL1 q (invBranchWord q [1, -1] v) < -9509 / 10000 := by
        rw [hw, coordL1_stateEval]; push_cast
        exact ⟨by linarith only [b1, b2b, b3b, b5b], by linarith only [b1, b2a, b3a, b5a]⟩
      simp only [List.length_cons, List.length_nil, (show 2 + (1 + 1) = 4 by norm_num),
        hpow4, hadd1]
      rw [abs_lt]
      exact ⟨by linarith only [hw1.1, hC1, hV'], by linarith only [hw1.2, hXp, hV']⟩
  · rw [not_lt] at hC1
    by_cases hC4 : (685 / 1000 : ℝ) + 2 * q.re * X ≤ Y
    · refine ⟨(3, []), by simp [coverFour], ?_, ?_⟩
      · simp only [List.length_nil, add_zero, invBranchWord_nil, hpow3, hadd2,
          hqinv.1]
        rw [abs_lt]
        exact ⟨by linarith only [hv2.1, hXn], by linarith only [hv2.2, hC1]⟩
      · simp only [List.length_nil, add_zero, invBranchWord_nil, hpow3, hadd1,
          hqinv.2]
        have hd1 : (-146 / 100 : ℝ) < (2 * q.re * X - Y) / ‖q‖ ^ 2 := by
          rw [lt_div_iff₀ (by linarith only [hmq2_lo])]
          nlinarith only [hmq2_lo, hqx2, hq.2.1, hXn, hYp]
        have hd2 : (2 * q.re * X - Y) / ‖q‖ ^ 2 < -3256 / 10000 := by
          rw [div_lt_iff₀ (by linarith only [hmq2_lo])]
          linarith only [hC4, hmq2_hi]
        rw [abs_lt]
        exact ⟨by linarith only [hv1.1, hd1, hV'], by linarith only [hv1.2, hd2, hV']⟩
    · rw [not_le] at hC4
      by_cases hC2 : X < -432 / 1000
      · have hw0 : invBranchWord q [1, -1, 0, 1] v = 1 := by
          have hf0 : q ^ 6 + 2 * q ^ 4 + q ^ 3 + q ^ 2 + 2 = 0 := by
            simpa only [aeval_witnessPoly] using hq.1
          have hveq : v = q ^ 4 + q ^ 2 + q - 1 := (witness_bicycle_identities hq).1
          simp only [invBranchWord_cons, invBranchWord_nil, hveq]
          push_cast; linear_combination (q ^ 2 - 1) * hf0
        have hw02 : coordL2 q 1 = coordL1 q q := by simp [coordL1, coordL2, sq]
        refine ⟨(0, [1, -1, 0, 1]), by simp [coverFour], ?_, ?_⟩
        · simp only [List.length_cons, List.length_nil, zero_add, hpow4, hw0, hadd2, hw02]
          rw [abs_lt]
          exact ⟨by linarith only [b2a, hYn],
            by nlinarith only [b2b, hC4, hC2, hqx1, hq.2.1]⟩
        · simp only [List.length_cons, List.length_nil, zero_add, hpow4, hw0, hadd1, b1]
          rw [abs_lt]
          exact ⟨by linarith only [hXn, hV'], by linarith only [hC2, hV']⟩
      · rw [not_lt] at hC2
        have hYbot : Y < -55 / 100 := by
          by_contra hYge
          rw [not_lt] at hYge
          have hqconv : ∀ a b c t u w : ℝ, 0 ≤ a → u ≤ t → t ≤ w →
              a * t ^ 2 + b * t + c ≤ max (a * u ^ 2 + b * u + c) (a * w ^ 2 + b * w + c) := by
            intro a b c t u w ha hu hw
            have h1 : a * (t - u) * (t - w) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha (sub_nonneg.mpr hu))
                (sub_nonpos.mpr hw)
            by_cases hcmp : a * u ^ 2 + b * u + c ≤ a * w ^ 2 + b * w + c
            · rw [max_eq_right hcmp]
              by_cases huw : u = w
              · have htu : t = u := le_antisymm (hw.trans huw.symm.le) hu
                rw [htu]; exact hcmp
              · have hpos : 0 < w - u := sub_pos.mpr (lt_of_le_of_ne (hu.trans hw) huw)
                have hdiff : (w - u) * ((a * t ^ 2 + b * t + c) - (a * w ^ 2 + b * w + c)) =
                    (w - u) * (a * (t - u) * (t - w)) +
                      (w - t) * ((a * u ^ 2 + b * u + c) - (a * w ^ 2 + b * w + c)) := by ring
                have hrhs : (w - u) * ((a * t ^ 2 + b * t + c) - (a * w ^ 2 + b * w + c)) ≤ 0 := by
                  nlinarith only [hdiff, h1, hpos, hw, hcmp]
                nlinarith only [hrhs, hpos]
            · rw [max_eq_left (le_of_not_ge hcmp)]
              have hpos : 0 < w - u := sub_pos.mpr (lt_of_le_of_ne (hu.trans hw)
                (fun heq => hcmp (by rw [heq])))
              have hdiff : (w - u) * ((a * t ^ 2 + b * t + c) - (a * u ^ 2 + b * u + c)) =
                  (w - u) * (a * (t - u) * (t - w)) +
                    (t - u) * ((a * w ^ 2 + b * w + c) - (a * u ^ 2 + b * u + c)) := by ring
              have hrhs : (w - u) * ((a * t ^ 2 + b * t + c) - (a * u ^ 2 + b * u + c)) ≤ 0 := by
                nlinarith only [hdiff, h1, hpos, hu, hcmp]
              nlinarith only [hrhs, hpos]
          let Yhi : ℝ := 685 / 1000 + 2 * q.re * X
          have hstepY := hqconv 1 (-2 * q.re * X) (‖q‖ ^ 2 * X ^ 2) Y (-55 / 100) Yhi
            zero_le_one hYge hC4.le
          have hcur : ‖q‖ ^ 2 * X ^ 2 - 2 * q.re * X * Y + Y ^ 2 =
              1 * Y ^ 2 + (-2 * q.re * X) * Y + ‖q‖ ^ 2 * X ^ 2 := by ring
          rw [← hcur] at hstepY
          rcases le_max_iff.mp hstepY with hbot | htop
          · have hstepX := hqconv (‖q‖ ^ 2) (11 / 10 * q.re) ((55 / 100) ^ 2) X
              (-432 / 1000) (384 / 1000) (by linarith only [hmq2_lo]) hC2 hC1
            have hbot_eq : 1 * (-55 / 100 : ℝ) ^ 2 + (-2 * q.re * X) * (-55 / 100) +
                ‖q‖ ^ 2 * X ^ 2 =
                ‖q‖ ^ 2 * X ^ 2 + (11 / 10 * q.re) * X + (55 / 100) ^ 2 := by ring
            rw [hbot_eq] at hbot
            rcases le_max_iff.mp (hbot.trans hstepX) with hc1 | hc2
            · nlinarith only [hQ_lo, hc1, hmq2_hi, hqx1]
            · nlinarith only [hQ_lo, hc2, hmq2_hi, hqx2]
          · have hstepX := hqconv (‖q‖ ^ 2) (137 / 100 * q.re) ((685 / 1000) ^ 2) X
              (-432 / 1000) (384 / 1000) (by linarith only [hmq2_lo]) hC2 hC1
            have htop_eq : 1 * Yhi ^ 2 + (-2 * q.re * X) * Yhi + ‖q‖ ^ 2 * X ^ 2 =
                ‖q‖ ^ 2 * X ^ 2 + (137 / 100 * q.re) * X + (685 / 1000) ^ 2 := by
              simp only [Yhi]; ring
            rw [htop_eq] at htop
            rcases le_max_iff.mp (htop.trans hstepX) with hc3 | hc4
            · nlinarith only [hQ_lo, hc3, hmq2_hi, hqx1]
            · nlinarith only [hQ_lo, hc4, hmq2_hi, hqx2]
        have hw29 : invBranchWord q [1, -1, 0] v = q⁻¹ * 2 := by
          have hf0 : q ^ 6 + 2 * q ^ 4 + q ^ 3 + q ^ 2 + 2 = 0 := by
            simpa only [aeval_witnessPoly] using hq.1
          have hmul : q * invBranchWord q [1, -1, 0] v = 2 := by
            have hveq : v = q ^ 4 + q ^ 2 + q - 1 := (witness_bicycle_identities hq).1
            simp only [invBranchWord_cons, invBranchWord_nil, hveq]
            push_cast; linear_combination (q ^ 2 - 1) * hf0
          rw [← hmul, inv_mul_cancel_left₀ hq0]
        have hw29_1 : coordL1 q (q⁻¹ * 2) = 0 := by
          simp [coordL1, mul_inv_cancel_left₀ hq0]
        have hw29_2 : coordL2 q (q⁻¹ * 2) = 2 := by
          have h1 : q ^ 2 * (q⁻¹ * 2) = ((2 : ℝ) : ℂ) * q := by push_cast; field_simp [hq0]
          rw [coordL2, h1, Complex.im_ofReal_mul, mul_div_cancel_right₀ _ hqy]
        refine ⟨(1, [1, -1, 0]), by simp [coverFour], ?_, ?_⟩
        · simp only [List.length_cons, List.length_nil, (show 1 + (1 + 1 + 1) = 4 by norm_num),
            hpow4, hw29, hadd2, hw29_2]
          rw [abs_lt]
          exact ⟨by linarith only [hYn], by linarith only [hYbot]⟩
        · simp only [List.length_cons, List.length_nil, (show 1 + (1 + 1 + 1) = 4 by norm_num),
            hpow4, hw29, hadd1, hw29_1, zero_add]
          rw [abs_lt]
          exact ⟨by linarith only [hC2, hV'], by linarith only [hC1, hV']⟩

private theorem witness_macroscopic_lower {q c : ℂ} (hq : IsWitnessRoot q)
    (hδ : ‖c - q‖ < 1 / 500) {u : List ℤ} (hu : ∀ d ∈ u, d ∈ diffDigits 2)
    (hcap : invBranchWord c u 1 ∈ canonicalTrap 2 c) :
    (1 / 82 : ℝ) * ‖q‖⁻¹ ^ u.length ≤ ‖c - q‖ := by
  obtain ⟨_, hqx1, hqx2, hqy1, hqy2, hmq2_lo, hmq2_hi, hmq_lo, hmq_hi⟩ := witnessRoot_ball hq
  have hqy : q.im ≠ 0 := by linarith only [hqy1]
  have hqlens : q ∈ canonicalLens 2 := (witnessPoly_irreducible_and_spectrum.2.2.2.2.2.2 q hq).2.2.1
  have hδy : ‖c - q‖ ≤ |q.im| / 2 := by
    rw [abs_of_pos (by linarith only [hqy1])]; linarith only [hδ, hqy1]
  have hc_lo : (1448 / 1000 : ℝ) < ‖c‖ := by
    have := norm_sub_norm_le q c; rw [norm_sub_rev] at this
    linarith only [hmq_lo, this, hδ]
  have hc_hi : ‖c‖ < 1453 / 1000 := by
    have : ‖c‖ ≤ ‖q‖ + ‖c - q‖ := by simpa only [add_sub_cancel] using norm_add_le q (c - q)
    linarith only [hmq_hi, this, hδ]
  have hcre : |c.re| < 203 / 1000 := by
    have : |c.re - q.re| ≤ ‖c - q‖ := by
      rw [← Complex.sub_re]; exact Complex.abs_re_le_norm (c - q)
    rw [abs_le] at this; rw [abs_lt]
    exact ⟨by linarith only [this.1, hqx1, hδ], by linarith only [this.2, hqx2, hδ]⟩
  have hclens : c ∈ canonicalLens 2 := by
    rw [canonicalLens_quad_iff]
    refine ⟨by linarith only [hc_lo], ?_⟩
    have hc2 : ‖c‖ ^ 2 < (1453 / 1000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hc_hi (norm_nonneg c) (by norm_num)
    norm_num at hc2 ⊢
    linarith only [hc2, hcre]
  have hc2_lo : (2096 / 1000 : ℝ) < ‖c‖ ^ 2 := by
    have : (1448 / 1000 : ℝ) ^ 2 < ‖c‖ ^ 2 :=
      pow_lt_pow_left₀ hc_lo (by norm_num) (by norm_num)
    linarith only [this]
  have hcinv : (3 / 2 : ℝ) + ((2 : ℝ) - 1) ≤ (‖c‖ ^ 2 - 2 * |c.re|) * (3 / 2) := by
    linarith only [hc2_lo, hcre]
  have hBw : ∀ w : ℂ, |coordL1 c w| < 3 / 2 → |coordL2 c w| < 3 / 2 + ((2 : ℝ) - 1) →
      ‖w‖ ≤ 5 / 2 := by
    intro w hw1 hw2
    rcases coord_diff_le hqy hδy 0 0 with ⟨hcy, _, _⟩
    have hid := coord_norm_sq hcy w
    have hs1 : coordL1 c w ^ 2 ≤ (3 / 2 : ℝ) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; exact hw1.le)
    have hs2 : coordL2 c w ^ 2 ≤ (5 / 2 : ℝ) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]; linarith only [hw2])
    have hmid : -2 * c.re * coordL1 c w * coordL2 c w ≤ 2 * (203 / 1000) * (3 / 2) * (5 / 2) := by
      have ha : |-2 * c.re * coordL1 c w * coordL2 c w| =
          2 * |c.re| * |coordL1 c w| * |coordL2 c w| := by
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos]
      have hb : 2 * |c.re| * |coordL1 c w| * |coordL2 c w| ≤
          2 * (203 / 1000) * (3 / 2) * (5 / 2) := by
        have h25 : |coordL2 c w| ≤ 5 / 2 := by linarith only [hw2]
        refine mul_le_mul (mul_le_mul (by linarith only [hcre]) hw1.le (abs_nonneg _)
          (by norm_num)) h25 (abs_nonneg _) (by norm_num)
      exact (le_abs_self _).trans (ha.le.trans hb)
    have hc2_hi : ‖c‖ ^ 2 < 2112 / 1000 := by
      have : ‖c‖ ^ 2 < (1453 / 1000 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hc_hi (norm_nonneg c) (by norm_num)
      linarith only [this]
    have hwsq : ‖w‖ ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by
      nlinarith only [hid, hs1, hs2, hmid, hc2_lo, hc2_hi, sq_nonneg ‖w‖, sq_nonneg (coordL1 c w)]
    exact le_of_not_gt (fun hgt => by nlinarith only [hwsq, hgt])
  have herr : 2 * ((2 * ‖q‖ + |q.im|) * |q.im| + ‖q‖ ^ 2) / q.im ^ 2 * (5 / 2) * ‖c - q‖ +
      8 * (2 : ℝ) * ‖q‖ * ‖c - q‖ ≤ (1 / 5 : ℝ) / 2 := by
    rw [abs_of_pos (by linarith only [hqy1])]
    have hnum : 2 * ((2 * ‖q‖ + q.im) * q.im + ‖q‖ ^ 2) < 17 := by
      nlinarith only [hmq_hi, hqy2, hmq2_hi, hqy1]
    have hqim2 : (2 : ℝ) < q.im ^ 2 := by nlinarith only [hqy1]
    have hdiv : 2 * ((2 * ‖q‖ + q.im) * q.im + ‖q‖ ^ 2) / q.im ^ 2 < 17 / 2 := by
      rw [div_lt_iff₀ (by linarith only [hqim2])]; nlinarith only [hnum, hqim2]
    have hd0 : 0 ≤ ‖c - q‖ := norm_nonneg _
    nlinarith only [hdiv, hmq_hi, hδ, hd0]
  have hsep : ∀ v : List ℤ, (∀ d ∈ v, d ∈ diffDigits 2) →
      (1 / 5 : ℝ) < max (|coordL1 q (invBranchWord q v 1)| - ((2 : ℝ) - 1 / 2 - |q.re|) / ‖q‖ ^ 2)
        (|coordL2 q (invBranchWord q v 1)| - ((2 : ℝ) - 1 / 2)) := by
    simpa only [(show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num)] using
      (witnessRoot_trap_separation_and_not_captured q hq).1
  have hlow := capture_depth_lower_of_gap (by norm_num) hqlens hqy
    (by norm_num : (2 : ℝ) - 1 / 2 ≤ 3 / 2) hsep hδy (by linarith only [hδ]) hclens hcinv
    (by norm_num : (0 : ℝ) < 5 / 2) hBw herr hu hcap
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hlow
  rw [abs_of_pos (by linarith only [hqy1])]
  have h1 : (68 / 100 : ℝ) < q.im / ‖q‖ ^ 2 := by
    rw [lt_div_iff₀ (by linarith only [hmq2_lo])]; linarith only [hqy1, hmq2_hi]
  have h2 : (18 / 100 : ℝ) < (‖q‖ - 1) / (5 / 2) := by linarith only [hmq_lo]
  have h2p : 0 < (‖q‖ - 1) / (5 / 2) := by linarith only [h2]
  nlinarith only [h1, h2, h2p]

private theorem witness_alive_orb {q : ℂ} (hq : IsWitnessRoot q) :
    ((1 / 3 : ℝ) < Real.log ‖q‖) ∧
    ∀ a b : ℕ, ∀ s : List ℤ,
      (s = [1, -1] ∨ s = [1, -1, 0, 1] ∨ s = [1, -1, 0] ∨ s = []) →
      ∀ p r : List ℤ, p ++ r = prefW ++ repeatWord loopA a ++ repeatWord loopB b ++ s →
        ‖invBranchWord q p 1‖ ≤ 5 / 2 := by
  obtain ⟨_, _, hqx2, hqy1, _, hmq2_lo, hmq2_hi, hmq_lo, _⟩ := witnessRoot_ball hq
  obtain ⟨b1, b2a, b2b, b3a, b3b, b4a, b4b, b5a, b5b, b6a, b6b, b7a, b7b, _, _⟩ :=
    witness_basis_coords hq
  obtain ⟨hv_eq, hfixA, hfixB, _, _, _⟩ := witness_bicycle_identities hq
  set v : ℂ := invBranchWord q prefW 1
  have hqpos : 0 < ‖q‖ := by linarith only [hmq_lo]
  have hqy : q.im ≠ 0 := by linarith only [hqy1]
  have hlogq_lo : (1 / 3 : ℝ) < Real.log ‖q‖ := by
    have h1 : Real.exp 1 < 3 := by
      have hm : (5 / 6 : ℝ) < Real.exp (-1 / 6) := by
        linarith only [Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)]
      have hp6 : (5 / 6 : ℝ) ^ 6 < Real.exp (-1) := by
        calc (5 / 6 : ℝ) ^ 6 < (Real.exp (-1 / 6)) ^ 6 :=
              pow_lt_pow_left₀ hm (by norm_num) (by norm_num)
          _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; norm_num
      rw [Real.exp_neg] at hp6
      have := mul_lt_mul_of_pos_right hp6 (Real.exp_pos 1)
      rw [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at this
      have h65 : ((5 / 6 : ℝ) ^ 6)⁻¹ < (3 : ℝ) := by norm_num
      nlinarith only [this, h65, Real.exp_pos 1]
    have h2 : (3 : ℝ) < ‖q‖ ^ 3 := by
      have : (145 / 100 : ℝ) ^ 3 < ‖q‖ ^ 3 :=
        pow_lt_pow_left₀ (by linarith only [hmq_lo]) (by norm_num) (by norm_num)
      linarith only [this]
    have hl := (Real.lt_log_iff_exp_lt (pow_pos hqpos 3)).mpr (h1.trans h2)
    rw [Real.log_pow] at hl; push_cast at hl; linarith only [hl]
  refine ⟨hlogq_lo, ?_⟩
  intro a b s hs p r hpr
  have h11 : ∀ u : List ℤ, (u.IsPrefix prefW ∧ invBranchWord q p 1 = invBranchWord q u 1) ∨
      ((u.IsPrefix loopA ∨ u.IsPrefix loopB) ∧ invBranchWord q p 1 = invBranchWord q u v) →
      ‖invBranchWord q p 1‖ ≤ 5 / 2 := by
    intro u hu
    have hstate_le : ∀ w : ℂ, |coordL1 q w| < 3 / 2 → |coordL2 q w| < 5 / 2 → ‖w‖ ≤ 5 / 2 := by
      intro w hw1 hw2
      have hid := coord_norm_sq hqy w
      have hs1 : coordL1 q w ^ 2 ≤ (3 / 2 : ℝ) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; exact hw1.le)
      have hs2 : coordL2 q w ^ 2 ≤ (5 / 2 : ℝ) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]; exact hw2.le)
      have hmid : -2 * q.re * coordL1 q w * coordL2 q w ≤
          2 * (201 / 1000) * (3 / 2) * (5 / 2) := by
        have ha : |-2 * q.re * coordL1 q w * coordL2 q w| =
            2 * q.re * |coordL1 q w| * |coordL2 q w| := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hq.2.1]
        have hb : 2 * q.re * |coordL1 q w| * |coordL2 q w| ≤
            2 * (201 / 1000) * (3 / 2) * (5 / 2) :=
          mul_le_mul (mul_le_mul (by linarith only [hqx2]) hw1.le (abs_nonneg _) (by norm_num))
            hw2.le (abs_nonneg _) (by norm_num)
        exact (le_abs_self _).trans (ha.le.trans hb)
      have hwsq : ‖w‖ ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by
        nlinarith only [hid, hs1, hs2, hmid, hmq2_lo, hmq2_hi, sq_nonneg ‖w‖,
          sq_nonneg (coordL1 q w)]
      exact le_of_not_gt (fun hgt => by nlinarith only [hwsq, hgt])
    have hterm : ∀ a u c : ℝ, |u - c| ≤ 1 / 100 → |a * (u - c)| ≤ |a| * (1 / 100) :=
      fun a u c h => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg a)
    have hlin6 : ∀ (u0 u1 u2 u3 u4 u5 c0 c1 c2 c3 c4 c5 B a0 a1 a2 a3 a4 a5 : ℝ),
        |u0 - c0| ≤ 1 / 100 → |u1 - c1| ≤ 1 / 100 → |u2 - c2| ≤ 1 / 100 →
        |u3 - c3| ≤ 1 / 100 → |u4 - c4| ≤ 1 / 100 → |u5 - c5| ≤ 1 / 100 →
        |a0 * c0 + a1 * c1 + a2 * c2 + a3 * c3 + a4 * c4 + a5 * c5| +
          (|a0| + |a1| + |a2| + |a3| + |a4| + |a5|) * (1 / 100) < B →
        |a0 * u0 + a1 * u1 + a2 * u2 + a3 * u3 + a4 * u4 + a5 * u5| < B := by
      intro u0 u1 u2 u3 u4 u5 c0 c1 c2 c3 c4 c5 B a0 a1 a2 a3 a4 a5 d0 d1 d2 d3 d4 d5 hB
      have hsp : a0 * u0 + a1 * u1 + a2 * u2 + a3 * u3 + a4 * u4 + a5 * u5 =
          (a0 * c0 + a1 * c1 + a2 * c2 + a3 * c3 + a4 * c4 + a5 * c5) +
          ((a0 * (u0 - c0) + a1 * (u1 - c1) + a2 * (u2 - c2)) +
           (a3 * (u3 - c3) + a4 * (u4 - c4) + a5 * (u5 - c5))) := by ring
      have he1 : |a0 * (u0 - c0) + a1 * (u1 - c1) + a2 * (u2 - c2)| ≤
          (|a0| + |a1| + |a2|) * (1 / 100) := by
        have t1 := (abs_add_le (a0 * (u0 - c0) + a1 * (u1 - c1)) (a2 * (u2 - c2))).trans
          (add_le_add (abs_add_le _ _) le_rfl)
        linarith only [t1, hterm a0 u0 c0 d0, hterm a1 u1 c1 d1, hterm a2 u2 c2 d2]
      have he2 : |a3 * (u3 - c3) + a4 * (u4 - c4) + a5 * (u5 - c5)| ≤
          (|a3| + |a4| + |a5|) * (1 / 100) := by
        have t1 := (abs_add_le (a3 * (u3 - c3) + a4 * (u4 - c4)) (a5 * (u5 - c5))).trans
          (add_le_add (abs_add_le _ _) le_rfl)
        linarith only [t1, hterm a3 u3 c3 d3, hterm a4 u4 c4 d4, hterm a5 u5 c5 d5]
      rw [hsp]
      have t0 := (abs_add_le (a0 * c0 + a1 * c1 + a2 * c2 + a3 * c3 + a4 * c4 + a5 * c5)
        ((a0 * (u0 - c0) + a1 * (u1 - c1) + a2 * (u2 - c2)) +
         (a3 * (u3 - c3) + a4 * (u4 - c4) + a5 * (u5 - c5)))).trans
        (add_le_add le_rfl (abs_add_le _ _))
      linarith only [t0, he1, he2, hB]
    have e1 : |coordL1 q 1 - 1| ≤ 1 / 100 := by rw [b1]; norm_num
    have e2 : |coordL1 q q - 40 / 100| ≤ 1 / 100 :=
      abs_le.mpr ⟨by linarith only [b2a], by linarith only [b2b]⟩
    have e3 : |coordL1 q (q ^ 2) - (-194 / 100)| ≤ 1 / 100 :=
      abs_le.mpr ⟨by linarith only [b3a], by linarith only [b3b]⟩
    have e4 : |coordL1 q (q ^ 3) - (-162 / 100)| ≤ 1 / 100 :=
      abs_le.mpr ⟨by linarith only [b4a], by linarith only [b4b]⟩
    have e5 : |coordL1 q (q ^ 4) - 344 / 100| ≤ 1 / 100 :=
      abs_le.mpr ⟨by linarith only [b5a], by linarith only [b5b]⟩
    have e6 : |coordL1 q (q ^ 5) - 478 / 100| ≤ 1 / 100 :=
      abs_le.mpr ⟨by linarith only [b6a], by linarith only [b6b]⟩
    have e7 : |coordL1 q (q ^ 6) - (-531 / 100)| ≤ 1 / 100 :=
      abs_le.mpr ⟨by linarith only [b7a], by linarith only [b7b]⟩
    have hcore : ∀ st : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ,
        (st = (1, 0, 0, 0, 0, 0) ∨ st = (0, 1, 0, 0, 0, 0) ∨ st = (1, 0, 1, 0, 0, 0) ∨
         st = (1, 1, 0, 1, 0, 0) ∨ st = (-1, 1, 1, 0, 1, 0) ∨ st = (0, -1, 1, 1, 0, 1) ∨
         st = (-1, 0, -2, 0, -1, 0) ∨ st = (1, -1, 0, -2, 0, -1) ∨
         st = (-1, -1, 1, 1, 0, 1) ∨ st = (-1, -1, -2, 0, -1, 0) ∨
         st = (0, -1, -1, -2, 0, -1)) → ‖stateEval q st‖ ≤ 5 / 2 := by
      intro st hst
      refine hstate_le _ ?_ ?_
      · rw [coordL1_stateEval]
        refine hlin6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e1 e2 e3 e4 e5 e6 ?_
        rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · rw [coordL2_stateEval]
        refine hlin6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e2 e3 e4 e5 e6 e7 ?_
        rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          norm_num
    have hv_st : v = stateEval q (-1, 1, 1, 0, 1, 0) := by
      rw [hv_eq]; simp [stateEval]; ring
    have hstep_eq : ∀ u' : List ℤ, ∀ st : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ,
        invBranchWord q u' (stateEval q st) = stateEval q (u'.foldl stateStep st) := by
      intro u'
      induction u' with
      | nil => intro _; rfl
      | cons e es ih =>
          intro st
          rw [invBranchWord_cons, ← stateStep_eval hq.1, List.foldl_cons]
          exact ih (stateStep st e)
    have h1_st : (1 : ℂ) = stateEval q (1, 0, 0, 0, 0, 0) := by simp [stateEval]
    have hpeel : ∀ {x : List ℤ} {a : ℤ} {l : List ℤ},
        x.IsPrefix (a :: l) → x = [] ∨ ∃ y : List ℤ, x = a :: y ∧ y.IsPrefix l := by
      intro x a l ⟨t, ht⟩
      cases x with
      | nil => exact Or.inl rfl
      | cons b y =>
          simp only [List.cons_append, List.cons.injEq] at ht
          exact Or.inr ⟨y, congrArg (· :: y) ht.1, ⟨t, ht.2⟩⟩
    have hnil : ∀ {x : List ℤ}, x.IsPrefix [] → x = [] := by
      intro x ⟨_, ht⟩; exact (List.append_eq_nil_iff.mp ht).1
    rcases hu with ⟨hpr', heq⟩ | ⟨hpr' | hpr', heq⟩
    · rw [heq, h1_st, hstep_eq]
      rcases hpeel hpr' with rfl | ⟨_, rfl, h1⟩; · exact hcore _ (by simp)
      rcases hpeel h1 with rfl | ⟨_, rfl, h2⟩; · exact hcore _ (by simp [stateStep])
      rcases hpeel h2 with rfl | ⟨_, rfl, h3⟩; · exact hcore _ (by simp [stateStep])
      rcases hpeel h3 with rfl | ⟨_, rfl, h4⟩; · exact hcore _ (by simp [stateStep])
      rw [hnil h4]; exact hcore _ (by simp [stateStep])
    · rw [heq, hv_st, hstep_eq]
      rcases hpeel hpr' with rfl | ⟨_, rfl, h1⟩; · exact hcore _ (by simp)
      rcases hpeel h1 with rfl | ⟨_, rfl, h2⟩; · exact hcore _ (by simp [stateStep])
      rcases hpeel h2 with rfl | ⟨_, rfl, h3⟩; · exact hcore _ (by simp [stateStep])
      rcases hpeel h3 with rfl | ⟨_, rfl, h4⟩; · exact hcore _ (by simp [stateStep])
      rcases hpeel h4 with rfl | ⟨_, rfl, h5⟩; · exact hcore _ (by simp [stateStep])
      rw [hnil h5]; exact hcore _ (by simp [stateStep])
    · rw [heq, hv_st, hstep_eq]
      rcases hpeel hpr' with rfl | ⟨_, rfl, h1⟩; · exact hcore _ (by simp)
      rcases hpeel h1 with rfl | ⟨_, rfl, h2⟩; · exact hcore _ (by simp [stateStep])
      rcases hpeel h2 with rfl | ⟨_, rfl, h3⟩; · exact hcore _ (by simp [stateStep])
      rcases hpeel h3 with rfl | ⟨_, rfl, h4⟩; · exact hcore _ (by simp [stateStep])
      rcases hpeel h4 with rfl | ⟨_, rfl, h5⟩; · exact hcore _ (by simp [stateStep])
      rcases hpeel h5 with rfl | ⟨_, rfl, h6⟩; · exact hcore _ (by simp [stateStep])
      rcases hpeel h6 with rfl | ⟨_, rfl, h7⟩; · exact hcore _ (by simp [stateStep])
      rcases hpeel h7 with rfl | ⟨_, rfl, h8⟩; · exact hcore _ (by simp [stateStep])
      rw [hnil h8]; exact hcore _ (by simp [stateStep])
  have hrep_pref : ∀ u : List ℤ, invBranchWord q u v = v → ∀ k : ℕ, ∀ m : List ℤ,
      m.IsPrefix (repeatWord u k) →
      ∃ t : List ℤ, t.IsPrefix u ∧ invBranchWord q m v = invBranchWord q t v := by
    intro u hfix k
    induction k with
    | zero =>
        intro m ⟨_, hm⟩
        have hm0 := (List.append_eq_nil_iff.mp hm).1; subst hm0
        exact ⟨[], List.nil_prefix, rfl⟩
    | succ k ih =>
        intro m ⟨r1, hr1⟩
        rw [repeatWord] at hr1
        rcases List.append_eq_append_iff.mp hr1 with ⟨w, hw1, _⟩ | ⟨w, hw1, hw2⟩
        · exact ih m ⟨w, hw1.symm⟩
        · exact ⟨w, ⟨r1, hw2.symm⟩,
            by rw [hw1, invBranchWord_append, repeatWord_fixed q u v hfix k]⟩
  rcases List.append_eq_append_iff.mp hpr with ⟨m1, hm1, _⟩ | ⟨m1, hm1, hm2⟩
  · rcases List.append_eq_append_iff.mp hm1.symm with ⟨m2, hm2, _⟩ | ⟨m2, hm2, hm3⟩
    · rcases List.append_eq_append_iff.mp hm2.symm with ⟨m3, hm3, _⟩ | ⟨m3, hm3, hm4⟩
      · exact h11 p (Or.inl ⟨⟨m3, hm3.symm⟩, rfl⟩)
      · rcases hrep_pref loopA hfixA a m3 ⟨_, hm4.symm⟩ with ⟨t, ht, hteq⟩
        exact h11 t (Or.inr ⟨Or.inl ht, by rw [hm3, invBranchWord_append, hteq]⟩)
    · rcases hrep_pref loopB hfixB b m2 ⟨_, hm3.symm⟩ with ⟨t, ht, hteq⟩
      exact h11 t (Or.inr ⟨Or.inr ht, by
        rw [hm2, invBranchWord_append, invBranchWord_append,
          repeatWord_fixed q loopA v hfixA a, hteq]⟩)
  · have hsB : m1.IsPrefix loopB := by
      have hs_sub : s.IsPrefix loopB := by
        rcases hs with rfl | rfl | rfl | rfl <;>
          [exact ⟨[0, 1, 0, -1, -1, 1], rfl⟩; exact ⟨[0, -1, -1, 1], rfl⟩;
           exact ⟨[1, 0, -1, -1, 1], rfl⟩; exact List.nil_prefix]
      exact List.IsPrefix.trans ⟨r, hm2.symm⟩ hs_sub
    exact h11 m1 (Or.inr ⟨Or.inr hsB, by
      rw [hm1, invBranchWord_append, invBranchWord_append, invBranchWord_append,
        repeatWord_fixed q loopA v hfixA a, repeatWord_fixed q loopB v hfixB b]⟩)

private theorem witness_bicycle_digits :
    (∀ d ∈ prefW, d ∈ diffDigits 2) ∧ (∀ d ∈ loopA, d ∈ diffDigits 2) ∧
    (∀ d ∈ loopB, d ∈ diffDigits 2) ∧
    (∀ p ∈ coverFour, (∀ d ∈ p.2, d ∈ diffDigits 2) ∧ p.1 + p.2.length ≤ 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd; simp only [prefW, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> (unfold diffDigits; norm_num)
  · intro d hd; simp only [loopA, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> (unfold diffDigits; norm_num)
  · intro d hd; simp only [loopB, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold diffDigits; norm_num)
  · intro p hp; simp only [coverFour, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨fun d hd => ?_, by simp⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> (unfold diffDigits; norm_num)
    · refine ⟨fun d hd => ?_, by simp⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> (unfold diffDigits; norm_num)
    · refine ⟨fun d hd => ?_, by simp⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> (unfold diffDigits; norm_num)
    · exact ⟨fun _ h => False.elim (List.not_mem_nil h), by simp⟩

private theorem witness_lin_err_lt {q : ℂ} (hq : IsWitnessRoot q) {b : ℕ} (hb5 : b < 5)
    {s : List ℤ} (hs : s = [1, -1] ∨ s = [1, -1, 0, 1] ∨ s = [1, -1, 0] ∨ s = [])
    (hsl : s.length ≤ 4) :
    let v := invBranchWord q prefW 1
    let cA := invBranchDeriv q loopA 0 v / (q ^ loopA.length - 1)
    let cB := invBranchDeriv q loopB 0 v / (q ^ loopB.length - 1)
    ‖q ^ s.length * (q ^ (b * loopB.length) * (cB - cA) - cB) + invBranchDeriv q s 0 v‖ <
      25000000 := by
  intro v cA cB
  obtain ⟨_, _, _, _, _, _, _, hmq_lo, hmq_hi⟩ := witnessRoot_ball hq
  obtain ⟨_, halive_orb⟩ := witness_alive_orb hq
  have hq1 : 1 < ‖q‖ := by linarith only [hmq_lo]
  have hqpos : 0 < ‖q‖ := zero_lt_one.trans hq1
  have hAlen : loopA.length = 5 := rfl
  have hBlen : loopB.length = 8 := rfl
  have hcA_bd : ‖cA‖ < 16 := by
    simp only [cA, hAlen, norm_div]
    have hdA := (invBranchWord_taylor_rem q q loopA v (by norm_num : (0 : ℝ) ≤ 5 / 2)
      (fun p r hpr => by
        have h := halive_orb 1 0 [] (by simp) (prefW ++ p) r
          (by simp [repeatWord, ← hpr, List.append_assoc])
        rwa [invBranchWord_append] at h)).1
    rw [max_self, max_eq_right hq1.le, hAlen] at hdA
    have hq5 : ‖q‖ ^ 5 < (1451 / 1000 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ (by linarith only [hmq_hi]) hqpos.le (by norm_num)
    have hq5l : (54 / 10 : ℝ) < ‖q ^ 5 - 1‖ := by
      have h1 := norm_sub_norm_le (q ^ 5) (1 : ℂ); simp only [norm_pow, norm_one] at h1
      have h2 := pow_lt_pow_left₀ (show (145 / 100 : ℝ) < ‖q‖ by linarith only [hmq_lo])
        (by norm_num) (by norm_num : 5 ≠ 0)
      linarith only [h1, h2]
    rw [div_lt_iff₀ (by linarith only [hq5l])]; nlinarith only [hdA, hq5, hq5l]
  have hcB_bd : ‖cB‖ < 22 := by
    simp only [cB, hBlen, norm_div]
    have hdB := (invBranchWord_taylor_rem q q loopB v (by norm_num : (0 : ℝ) ≤ 5 / 2)
      (fun p r hpr => by
        have h := halive_orb 0 1 [] (by simp) (prefW ++ p) r
          (by simp [repeatWord, ← hpr, List.append_assoc])
        rwa [invBranchWord_append] at h)).1
    rw [max_self, max_eq_right hq1.le, hBlen] at hdB
    have hq8 : ‖q‖ ^ 8 < (1451 / 1000 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ (by linarith only [hmq_hi]) hqpos.le (by norm_num)
    have hq8l : (185 / 10 : ℝ) < ‖q ^ 8 - 1‖ := by
      have h1 := norm_sub_norm_le (q ^ 8) (1 : ℂ); simp only [norm_pow, norm_one] at h1
      have h2 := pow_lt_pow_left₀ (show (145 / 100 : ℝ) < ‖q‖ by linarith only [hmq_lo])
        (by norm_num) (by norm_num : 8 ≠ 0)
      linarith only [h1, h2]
    rw [div_lt_iff₀ (by linarith only [hq8l])]; nlinarith only [hdB, hq8, hq8l]
  have hds_bd : ‖invBranchDeriv q s 0 v‖ < 50 := by
    have hds := (invBranchWord_taylor_rem q q s v (by norm_num : (0 : ℝ) ≤ 5 / 2)
      (fun p r hpr => by
        have h := halive_orb 0 0 s hs (prefW ++ p) r
          (by simp [repeatWord, ← hpr, List.append_assoc])
        rwa [invBranchWord_append] at h)).1
    rw [max_self, max_eq_right hq1.le] at hds
    have h1 : (s.length : ℝ) ≤ 4 := by exact_mod_cast hsl
    have h2 : ‖q‖ ^ s.length ≤ (1451 / 1000 : ℝ) ^ 4 :=
      (pow_le_pow_right₀ hq1.le hsl).trans
        (pow_le_pow_left₀ hqpos.le (by linarith only [hmq_hi]) 4)
    nlinarith only [hds, h1, h2]
  have hp4 : (14501 / 10000 : ℝ) ^ 4 ≤ 443 / 100 := by norm_num
  have hq32 : ‖q‖ ^ (b * loopB.length) ≤ (443 / 100 : ℝ) ^ 8 :=
    ((pow_le_pow_right₀ hq1.le (show b * loopB.length ≤ 32 by rw [hBlen]; omega)).trans
      (pow_le_pow_left₀ hqpos.le (show ‖q‖ ≤ 14501 / 10000 by linarith only [hmq_hi]) 32)).trans
      (by rw [show (32 : ℕ) = 4 * 8 by norm_num, pow_mul]
          exact pow_le_pow_left₀ (by positivity) hp4 8)
  have hq4 : ‖q‖ ^ s.length ≤ 443 / 100 :=
    ((pow_le_pow_right₀ hq1.le hsl).trans
      (pow_le_pow_left₀ hqpos.le (show ‖q‖ ≤ 14501 / 10000 by linarith only [hmq_hi]) 4)).trans hp4
  have hcBA : ‖cB - cA‖ ≤ 38 := (norm_sub_le _ _).trans (by linarith only [hcA_bd, hcB_bd])
  have ht1 := norm_add_le (q ^ s.length * (q ^ (b * loopB.length) * (cB - cA) - cB))
    (invBranchDeriv q s 0 v)
  rw [norm_mul, norm_pow] at ht1
  have ht2 := norm_sub_le (q ^ (b * loopB.length) * (cB - cA)) cB
  rw [norm_mul, norm_pow] at ht2
  have ht3 := mul_le_mul_of_nonneg_left ht2 (pow_nonneg hqpos.le s.length)
  have hprod : ‖q‖ ^ s.length * (‖q‖ ^ (b * loopB.length) * ‖cB - cA‖ + ‖cB‖) ≤
      (443 / 100 : ℝ) * ((443 / 100 : ℝ) ^ 8 * 38 + 22) :=
    mul_le_mul hq4 (add_le_add (mul_le_mul hq32 hcBA (norm_nonneg _) (by norm_num))
      hcB_bd.le) (by positivity) (by norm_num)
  have hnum : (443 / 100 : ℝ) * ((443 / 100 : ℝ) ^ 8 * 38 + 22) + 50 < 25000000 := by norm_num
  linarith only [ht1, ht3, hprod, hds_bd, hnum]

private theorem witness_punctured_one {q c : ℂ} (hq : IsWitnessRoot q)
    (hδ0 : 0 < ‖c - q‖) (hδ : ‖c - q‖ < (10 : ℝ)⁻¹ ^ 9) :
    c ∈ capturedSet 2 ∧
      |(captureDepth 2 c : ℝ) - Real.log (1 / ‖c - q‖) / Real.log ‖q‖| ≤ 12 := by
  obtain ⟨_, hqx1, hqx2, hqy1, hqy2, hmq2_lo, hmq2_hi, hmq_lo, hmq_hi⟩ := witnessRoot_ball hq
  obtain ⟨_, hfixA, hfixB, _, hα_lo, hα_hi⟩ := witness_bicycle_identities hq
  obtain ⟨hP0_d, hA_d, hB_d, hcov_d⟩ := witness_bicycle_digits
  obtain ⟨hlogq_lo, halive_orb⟩ := witness_alive_orb hq
  have hqy : q.im ≠ 0 := by linarith only [hqy1]
  have hq1 : 1 < ‖q‖ := by linarith only [hmq_lo]
  have hqpos : 0 < ‖q‖ := zero_lt_one.trans hq1
  have hlogq : 0 < Real.log ‖q‖ := Real.log_pos hq1
  have hAlen : loopA.length = 5 := rfl
  have hBlen : loopB.length = 8 := rfl
  set v : ℂ := invBranchWord q prefW 1
  set α0 : ℂ := invBranchDeriv q prefW 0 1 + invBranchDeriv q loopA 0 v / (q ^ loopA.length - 1)
  have hα8 : (8 : ℝ) < ‖α0‖ := by change 8 < ‖_ + _ / (q ^ 5 - 1)‖; exact hα_lo
  have hα13 : ‖α0‖ < 13 := by change ‖_ + _ / (q ^ 5 - 1)‖ < 13; exact hα_hi
  have hαp : 0 < ‖α0‖ := by linarith only [hα8]
  have hδy : ‖c - q‖ ≤ |q.im| / 2 := by
    rw [abs_of_pos (by linarith only [hqy1])]; linarith only [hδ, hqy1]
  have hclens : c ∈ canonicalLens 2 := by
    rw [canonicalLens_quad_iff]
    have h1 : ‖c‖ ≤ ‖q‖ + ‖c - q‖ := by simpa only [add_sub_cancel] using norm_add_le q (c - q)
    have h2 := norm_sub_norm_le q c; rw [norm_sub_rev] at h2
    have h3 : |c.re - q.re| ≤ ‖c - q‖ := Complex.sub_re c q ▸ Complex.abs_re_le_norm (c - q)
    have hcre : |c.re| < 201 / 1000 := abs_lt.mpr
      ⟨by linarith only [(abs_le.mp h3).1, hqx1, hδ],
       by linarith only [(abs_le.mp h3).2, hqx2, hδ]⟩
    have hc2 := pow_lt_pow_left₀ (show ‖c‖ < 1451 / 1000 by linarith only [h1, hmq_hi, hδ])
      (norm_nonneg c) (by norm_num : 2 ≠ 0)
    exact ⟨by linarith only [hmq_lo, h2, hδ], by norm_num at hc2 ⊢; linarith only [hc2, hcre]⟩
  have hsmall : ‖q‖ ^ (40 + 4) * (‖α0‖ * ‖c - q‖) < 33 / 50 := by
    have hp4 : (14501 / 10000 : ℝ) ^ 4 < 443 / 100 := by norm_num
    have hp : ‖q‖ ^ (40 + 4) < (443 / 100 : ℝ) ^ 11 :=
      (pow_lt_pow_left₀ (show ‖q‖ < 14501 / 10000 by linarith only [hmq_hi]) hqpos.le
        (by norm_num)).trans
        (by rw [show (40 + 4 : ℕ) = 4 * 11 by norm_num, pow_mul]
            exact pow_lt_pow_left₀ hp4 (by positivity) (by norm_num))
    have ha : ‖α0‖ * ‖c - q‖ < 13 * (10 : ℝ)⁻¹ ^ 9 := mul_lt_mul' hα13.le hδ hδ0.le (by norm_num)
    exact (mul_lt_mul'' hp ha (by positivity) (by positivity)).trans (by norm_num)
  obtain ⟨m, L, hmL, hL40, hξ_lo, hξ_hi, _, hm_lt⟩ := scale_annulus_ceil hq1
    (by norm_num : (0 : ℝ) < 33 / 50)
    (show ‖q‖ * (33 / 50) ≤ 193 / 200 by linarith only [hmq_hi])
    hαp hδ0 40 4 hsmall
  set ξ : ℂ := q ^ m * α0 * (c - q)
  rcases witness_annulus_cover hq ξ hξ_lo hξ_hi with ⟨⟨j, s⟩, hps, hcov2, hcov1⟩
  rcases hcov_d (j, s) hps with ⟨hs_d, hjs_le⟩
  dsimp only at hs_d hjs_le
  have hs_cases : s = [1, -1] ∨ s = [1, -1, 0, 1] ∨ s = [1, -1, 0] ∨ s = [] := by
    simp only [coverFour, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hps
    rcases hps with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  rcases frobenius_coprime (by norm_num : 1 ≤ 5) (by norm_num : 1 ≤ 8) (by norm_num)
    (L + j) (by omega) with ⟨a, b, hb5, hLj⟩
  set W : List ℤ := prefW ++ repeatWord loopA a ++ repeatWord loopB b ++ s
  have hWm4 : W.length ≤ m + 4 := by
    have : prefW.length = 4 := rfl
    simp only [W, List.length_append, repeatWord_length, hAlen, hBlen] at *; omega
  have htraw_lt : Real.log ((33 / 50 : ℝ) / (‖α0‖ * ‖c - q‖)) / Real.log ‖q‖ <
      Real.log (1 / ‖c - q‖) / Real.log ‖q‖ :=
    div_lt_div_of_pos_right (Real.log_lt_log (by positivity)
      ((div_lt_div_iff₀ (mul_pos hαp hδ0) hδ0).mpr (by nlinarith only [hα8, hδ0]))) hlogq
  have hW_up : (W.length : ℝ) ≤ Real.log (1 / ‖c - q‖) / Real.log ‖q‖ + 5 := by
    have h1 : (W.length : ℝ) ≤ (m : ℝ) + 4 := by exact_mod_cast hWm4
    linarith only [h1, hm_lt, htraw_lt]
  have hW2δ : (W.length : ℝ) ^ 2 * ‖c - q‖ < 1 / 1000 := by
    have hnn : 0 ≤ Real.log (1 / ‖c - q‖) :=
      Real.log_nonneg ((one_le_div hδ0).mpr (show ‖c - q‖ ≤ 1 by linarith only [hδ]))
    have h3 : Real.log (1 / ‖c - q‖) / Real.log ‖q‖ ≤ 3 * Real.log (1 / ‖c - q‖) :=
      (div_le_iff₀ hlogq).mpr (by nlinarith only [hnn, hlogq_lo])
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by linarith only [hW_up, h3]) 2) hδ0.le).trans_lt (log_inv_sq_tiny hδ0 hδ)
  have hWδ : (W.length : ℝ) * ‖c - q‖ ≤ Real.log 2 := by
    have hW1 : (1 : ℝ) ≤ (W.length : ℝ) := by
      have : prefW.length = 4 := rfl
      exact_mod_cast (show 1 ≤ W.length by simp only [W, List.length_append]; omega)
    have : (W.length : ℝ) * ‖c - q‖ < 1 / 2 := by nlinarith only [hW2δ, hW1, hδ0]
    linarith only [this, half_lt_log_two]
  obtain ⟨hW_d, _, hW_q, htay⟩ := bicycle_word_taylor hq1 hP0_d hA_d hB_d hs_d
    (by rw [hAlen]; norm_num) (by rw [hBlen]; norm_num) hfixA hfixB hmL hLj.symm
    (by norm_num : (0 : ℝ) ≤ 5 / 2) (halive_orb a b s hs_cases) hWδ
  have hqWδ : ‖q‖ ^ W.length * ‖c - q‖ < 1 := by
    have hqm : ‖q‖ ^ m * ‖c - q‖ ≤ (193 / 200) / 8 := by
      have : ‖q‖ ^ m * (8 * ‖c - q‖) ≤ 193 / 200 :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hα8.le hδ0.le)
          (by positivity)).trans (by simpa only [ξ, norm_mul, norm_pow, mul_assoc] using hξ_hi)
      linarith only [this]
    calc ‖q‖ ^ W.length * ‖c - q‖
        ≤ ‖q‖ ^ 4 * (‖q‖ ^ m * ‖c - q‖) := by
          simpa only [pow_add, mul_comm (‖q‖ ^ m), mul_assoc] using
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1.le hWm4) hδ0.le
      _ ≤ (1451 / 1000 : ℝ) ^ 4 * ((193 / 200) / 8) := mul_le_mul
          (pow_le_pow_left₀ hqpos.le (show ‖q‖ ≤ 1451 / 1000 by linarith only [hmq_hi]) 4) hqm
          (by positivity) (by norm_num)
      _ < 1 := by norm_num
  set z_lin : ℂ := invBranchWord q s v + q ^ (j + s.length) * q⁻¹ ^ 4 * ξ
  have hwd : ‖invBranchWord c W 1 - z_lin‖ < 31 / 1000 := by
    have hl := mul_lt_mul''
      (witness_lin_err_lt hq hb5 hs_cases (by omega))
      hδ (norm_nonneg _) hδ0.le
    have hq2 : 2 * (5 / 2 : ℝ) * (‖q‖ ^ W.length * ‖c - q‖) * ((W.length : ℝ) ^ 2 * ‖c - q‖) <
        5 / 1000 := by
      nlinarith only [hqWδ, hW2δ, mul_pos (pow_pos hqpos W.length) hδ0,
        mul_nonneg (sq_nonneg (W.length : ℝ)) hδ0.le]
    linarith only [htay, hl, hq2, (show (25000000 : ℝ) * (10 : ℝ)⁻¹ ^ 9 = 25 / 1000 by norm_num)]
  have hwc_le : ‖invBranchWord c W 1‖ < 4 := by
    have hs1 : ‖invBranchWord q s v‖ ≤ 5 / 2 :=
      hW_q ▸ halive_orb a b s hs_cases W [] (List.append_nil W)
    have hs2 : ‖q ^ (j + s.length) * q⁻¹ ^ 4 * ξ‖ < 1 := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv]
      have hp : ‖q‖ ^ (j + s.length) * ‖q‖⁻¹ ^ 4 ≤ 1 :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1.le hjs_le) (by positivity)).trans_eq
          (by rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 4 hqpos.ne')])
      nlinarith only [hp, hξ_hi, norm_nonneg ξ]
    have htri : ‖invBranchWord c W 1‖ ≤ ‖invBranchWord c W 1 - z_lin‖ + ‖z_lin‖ := by
      simpa only [sub_add_cancel] using norm_add_le (invBranchWord c W 1 - z_lin) z_lin
    linarith only [htri, hwd, norm_add_le (invBranchWord q s v)
      (q ^ (j + s.length) * q⁻¹ ^ 4 * ξ), hs1, hs2]
  have htrap : invBranchWord c W 1 ∈ canonicalTrap 2 c := by
    have hqim_p : 0 < q.im := by linarith only [hqy1]
    have hqim2 : (2 : ℝ) < q.im ^ 2 := by nlinarith only [hqy1]
    have h2eq : ((2 : ℕ) : ℝ) - 1 / 2 = 3 / 2 := by norm_num
    refine trap_of_zlin_approx (by norm_num) hq1 hqy hδy
      (show ‖c - q‖ ≤ 1 / 4 by linarith only [hδ])
      (by rwa [h2eq]) (by rwa [h2eq]) ?_ ?_
    · rw [abs_of_pos hqim_p]
      have hr2 : ‖q‖ ^ 2 / q.im < 3 / 2 :=
        (div_lt_iff₀ hqim_p).mpr (by linarith only [hmq2_hi, hqy1])
      have hk2 : 2 * ((2 * ‖q‖ + q.im) * q.im + ‖q‖ ^ 2) / q.im ^ 2 < 9 :=
        (div_lt_iff₀ (by linarith only [hqim2])).mpr
          (by nlinarith only [hmq_hi, hqy2, hmq2_hi, hqim2])
      have t1 := mul_lt_mul'' hr2 hwd (by positivity) (norm_nonneg _)
      have t2 := mul_lt_mul'' (mul_lt_mul'' hk2 hwc_le (by positivity) (norm_nonneg _)) hδ
        (by positivity) hδ0.le
      linarith only [t1, t2,
        (show (3 / 2 : ℝ) * (31 / 1000) + 9 * 4 * (10 : ℝ)⁻¹ ^ 9 < 1 / 20 by norm_num)]
    · rw [abs_of_pos hqim_p]
      have hr1 : ‖q‖ / q.im < 11 / 10 :=
        (div_lt_iff₀ hqim_p).mpr (by linarith only [hmq_hi, hqy1])
      have hk1 : 2 * (‖q‖ + q.im) / q.im ^ 2 < 3 :=
        (div_lt_iff₀ (by linarith only [hqim2])).mpr (by linarith only [hmq_hi, hqy2, hqim2])
      have t1 := mul_lt_mul'' hr1 hwd (by positivity) (norm_nonneg _)
      have t2 := mul_lt_mul'' (mul_lt_mul'' hk1 hwc_le (by positivity) (norm_nonneg _)) hδ
        (by positivity) hδ0.le
      have t3 : 8 * ((2 : ℕ) : ℝ) * ‖q‖ * ‖c - q‖ < 25 * (10 : ℝ)⁻¹ ^ 9 :=
        mul_lt_mul'' (by norm_num; linarith only [hmq_hi]) hδ (by positivity) hδ0.le
      linarith only [t1, t2, t3, (show (11 / 10 : ℝ) * (31 / 1000) + 3 * 4 * (10 : ℝ)⁻¹ ^ 9 +
        25 * (10 : ℝ)⁻¹ ^ 9 < 1 / 20 by norm_num)]
  rcases coord_diff_le hqy hδy 0 0 with ⟨hcy, _, _⟩
  have hcapW : IsCapturedAtDepth 2 c W.length :=
    (isCapturedAtDepth_norm_iff (by norm_num) c W.length).mpr ⟨hclens, hcy, W, rfl, hW_d, htrap⟩
  refine ⟨⟨W.length, hcapW⟩, ?_⟩
  have hleW : (captureDepth 2 c : ℝ) ≤ (W.length : ℝ) := by exact_mod_cast Nat.sInf_le hcapW
  have hmem_d : IsCapturedAtDepth 2 c (captureDepth 2 c) :=
    Nat.sInf_mem (show {j : ℕ | IsCapturedAtDepth 2 c j}.Nonempty from ⟨W.length, hcapW⟩)
  rcases (isCapturedAtDepth_norm_iff (by norm_num) c (captureDepth 2 c)).mp hmem_d with
    ⟨_, _, u, hulen, hu, hucap⟩
  have hlow := hulen ▸ witness_macroscopic_lower hq (by linarith only [hδ]) hu hucap
  have h1 : 1 / ‖c - q‖ ≤ 82 * ‖q‖ ^ captureDepth 2 c := by
    rw [div_le_iff₀ hδ0]
    have hm := mul_le_mul_of_nonneg_left hlow
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 82) (pow_nonneg hqpos.le (captureDepth 2 c)))
    have hcan : 82 * ‖q‖ ^ captureDepth 2 c * ((1 / 82 : ℝ) * ‖q‖⁻¹ ^ captureDepth 2 c) = 1 := by
      rw [inv_pow, show 82 * ‖q‖ ^ captureDepth 2 c *
        ((1 / 82 : ℝ) * (‖q‖ ^ captureDepth 2 c)⁻¹) =
        ‖q‖ ^ captureDepth 2 c * (‖q‖ ^ captureDepth 2 c)⁻¹ by ring,
        mul_inv_cancel₀ (pow_ne_zero _ hqpos.ne')]
    rwa [hcan] at hm
  have h82 : (82 : ℝ) < ‖q‖ ^ 12 := lt_of_le_of_lt (by norm_num)
    (pow_lt_pow_left₀ (show (145 / 100 : ℝ) < ‖q‖ by linarith only [hmq_lo])
      (by norm_num) (by norm_num))
  have h2 : 1 / ‖c - q‖ < ‖q‖ ^ (captureDepth 2 c + 12) := by
    rw [pow_add, mul_comm _ (‖q‖ ^ 12)]
    exact h1.trans_lt (mul_lt_mul_of_pos_right h82 (pow_pos hqpos _))
  have h3 := Real.log_lt_log (one_div_pos.mpr hδ0) h2
  rw [Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at h3
  have h4 := (div_lt_iff₀ hlogq).mpr h3
  exact abs_le.mpr ⟨by linarith only [h4], by linarith only [hleW, hW_up]⟩

/-- **Explicit Punctured-Disk Capture, Isolation, and Logarithmic Capture-Depth Law at `q_*`**
(resolving the `n = 2` non-emptiness, isolation, and Theorem C(ii)-type depth-law parts of
arXiv:2612.00498v1, Section 8, Question 8.1, p. 34): every `c ∈ ℂ` with `0 < ‖c - q_*‖ < 10^{-9}`
is captured at finite depth `kappa_2(c)` satisfying
`|kappa_2(c) - log(1 / ‖c - q_*‖) / log ‖q_*‖| ≤ 12`, so `ball(q_*, 10^{-9}) ⊆ M_2`,
`ball(q_*, 10^{-9}) ∩ Upsilon_2 = {q_*}`, and `q_* ∈ Upsilon_2 ∩ interior(M_2)`. -/
theorem witnessRoot_punctured_disk_capture_and_log_depth (q : ℂ) (hq : IsWitnessRoot q) :
    (∀ c : ℂ, 0 < ‖c - q‖ → ‖c - q‖ < (10 : ℝ)⁻¹ ^ 9 →
      c ∈ capturedSet 2 ∧
      |(captureDepth 2 c : ℝ) - Real.log (1 / ‖c - q‖) / Real.log ‖q‖| ≤ 12) ∧
    Metric.ball q ((10 : ℝ)⁻¹ ^ 9) ⊆ connectednessLocus 2 ∧
    Metric.ball q ((10 : ℝ)⁻¹ ^ 9) ∩ uncapturedSet 2 = {q} ∧
    q ∈ uncapturedSet 2 ∩ interior (connectednessLocus 2) := by
  obtain ⟨_, _, _, _, _, _, _, hmq_lo, _⟩ := witnessRoot_ball hq
  obtain ⟨_, hfixA, hfixB, _, _, _⟩ := witness_bicycle_identities hq
  obtain ⟨hP0_d, hA_d, hB_d, _⟩ := witness_bicycle_digits
  have hq1 : 1 < ‖q‖ := by linarith only [hmq_lo]
  have hmain : ∀ c : ℂ, 0 < ‖c - q‖ → ‖c - q‖ < (10 : ℝ)⁻¹ ^ 9 →
      c ∈ capturedSet 2 ∧
      |(captureDepth 2 c : ℝ) - Real.log (1 / ‖c - q‖) / Real.log ‖q‖| ≤ 12 :=
    fun _ h0 h1 => witness_punctured_one hq h0 h1
  have hqM : q ∈ connectednessLocus 2 := by
    have hunc := bicycle_addresses_uncountable hq1 (by norm_num : 2 ≤ 2) prefW loopA loopB
      hP0_d hA_d hB_d (by simp [loopA]) (by simp [loopB]) (by simp [loopA, loopB]) hfixA hfixB
    have hne : ({t : ℕ → ℤ | (∀ k : ℕ, t k ∈ collinearDigits (2 * 2 - 1)) ∧
        HasSum (fun k : ℕ => (t k : ℂ) * q⁻¹ ^ k) (2 * q)}).Nonempty := by
      by_contra he
      exact hunc (by rw [Set.not_nonempty_iff_eq_empty.mp he]; exact Set.countable_empty)
    exact ⟨hq1, connected_of_markedPoint hq1 (by norm_num) hne⟩
  have hball_M : Metric.ball q ((10 : ℝ)⁻¹ ^ 9) ⊆ connectednessLocus 2 := fun c hc => by
    by_cases hcq : c = q
    · rwa [hcq]
    · exact interior_subset
        ((canonicalLens_eq_and_capturedSet_open_subset_interior 2 (by norm_num)).2.2.2.2
          (hmain c (norm_pos_iff.mpr (sub_ne_zero.mpr hcq))
            (by simpa [Metric.mem_ball, dist_eq_norm] using hc)).1).1
  have hspec := witnessPoly_irreducible_and_spectrum.2.2.2.2.2.2 q hq
  have hq_ups : q ∈ uncapturedSet 2 := ⟨⟨hqM, hspec.2.2.1⟩, fun h => h.elim
    (witnessRoot_trap_separation_and_not_captured q hq).2 hspec.2.2.2.1⟩
  refine ⟨hmain, hball_M, ?_, ⟨hq_ups, mem_interior.mpr ⟨Metric.ball q ((10 : ℝ)⁻¹ ^ 9),
    hball_M, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩⟩
  ext c; simp only [Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, Set.mem_singleton_iff]
  refine ⟨fun ⟨hδ, hcu⟩ => ?_, fun h => by subst h; exact ⟨by norm_num, hq_ups⟩⟩
  by_contra hne
  exact hcu.2 (Or.inl (hmain c (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hδ).1)

/-- Theorem C(iii)-type exponential height-`1` polynomial root separation at the witness root `q_*`:
every complex root `c` of every nonzero integer polynomial `P ∈ ℤ[X]` of degree `d` and height at
most `1` (`|P.coeff j| ≤ 1` for all `j`) satisfies `10^{-3} ‖q_*‖^{-d} ≤ ‖c - q_*‖`. -/
theorem witnessRoot_height_one_root_separation (q : ℂ) (hq : IsWitnessRoot q)
    (d : ℕ) (P : Polynomial ℤ) (hP0 : P ≠ 0) (hdeg : P.natDegree = d)
    (hH : ∀ j : ℕ, |P.coeff j| ≤ 1) (c : ℂ) (hroot : Polynomial.aeval c P = 0) :
    (1 / 1000 : ℝ) * ‖q‖⁻¹ ^ d ≤ ‖c - q‖ := by
  have hq1 : 1 < ‖q‖ := by linarith only [(witnessRoot_ball hq).2.2.2.2.2.2.2.1]
  by_cases hδ : ‖c - q‖ < 1 / 500
  · have hlc_ne : P.coeff d ≠ 0 := by rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hlc_abs : |P.coeff d| ≤ 1 := hH d
    have hlc : P.coeff d = 1 ∨ P.coeff d = -1 := by rw [abs_le] at hlc_abs; omega
    let sgn : ℤ := P.coeff d
    let u : List ℤ := (List.range d).map (fun k => -sgn * P.coeff (d - 1 - k))
    have hulen : u.length = d := by simp [u]
    have hud : ∀ e ∈ u, e ∈ diffDigits 2 := by
      intro e he
      rcases List.mem_map.mp he with ⟨k, _, rfl⟩
      change |-sgn * P.coeff (d - 1 - k)| ≤ (2 : ℤ) - 1
      have habs : |-sgn * P.coeff (d - 1 - k)| = |P.coeff (d - 1 - k)| := by
        rcases hlc with h1 | h1 <;> simp [sgn, h1]
      rw [habs]; simpa using hH (d - 1 - k)
    have hword_eval : ∀ m : ℕ, ∀ f : ℕ → ℤ,
        invBranchWord c ((List.range m).map f) 1 =
          c ^ m - ∑ k ∈ Finset.range m, (f k : ℂ) * c ^ (m - 1 - k) := by
      intro m f
      induction m with
      | zero => simp [invBranchWord]
      | succ m ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, invBranchWord_append, ih]
          simp only [invBranchWord_cons, invBranchWord_nil, Finset.sum_range_succ,
            Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, pow_succ', mul_sub,
            Finset.mul_sum]
          have hsum : (∑ x ∈ Finset.range m, c * ((f x : ℂ) * c ^ (m - 1 - x))) =
              ∑ x ∈ Finset.range m, (f x : ℂ) * c ^ (m - x) := by
            refine Finset.sum_congr rfl (fun x hx => ?_)
            have hlt : x < m := Finset.mem_range.mp hx
            have hexp : m - x = (m - 1 - x) + 1 := by omega
            rw [hexp, pow_succ']
            ring
          rw [hsum]
          ring
    have hzero : invBranchWord c u 1 = 0 := by
      rw [hword_eval]
      have hsum_flip : (∑ k ∈ Finset.range d, ((-sgn * P.coeff (d - 1 - k) : ℤ) : ℂ) *
            c ^ (d - 1 - k)) =
          -(sgn : ℂ) * ∑ j ∈ Finset.range d, (P.coeff j : ℂ) * c ^ j := by
        rw [Finset.mul_sum, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl (fun k hk_mem => ?_)
        have hk : k < d := Finset.mem_range.mp hk_mem
        rw [show d - 1 - (d - 1 - k) = k by omega]
        push_cast; ring
      rw [hsum_flip]
      have hPeval : (sgn : ℂ) * c ^ d + ∑ j ∈ Finset.range d, (P.coeff j : ℂ) * c ^ j = 0 := by
        have h := hroot
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, hdeg, Finset.sum_range_succ,
          add_comm] at h
        simpa [sgn] using h
      have hs2 : (sgn : ℂ) * (sgn : ℂ) = 1 := by rcases hlc with h1 | h1 <;> simp [sgn, h1]
      linear_combination (sgn : ℂ) * hPeval - hs2 * c ^ d
    have htrap0 : (0 : ℂ) ∈ canonicalTrap 2 c := by
      refine ⟨by simp [coordL2]; norm_num, ?_⟩
      simp only [coordL1, mul_zero, Complex.zero_im, zero_div, abs_zero]
      have hre : |c.re - q.re| ≤ ‖c - q‖ := by
        rw [← Complex.sub_re]; exact Complex.abs_re_le_norm (c - q)
      have hqx2 := (witnessRoot_ball hq).2.2.1
      have hcre : |c.re| < 1 / 2 := by
        rw [abs_le] at hre; rw [abs_lt]
        exact ⟨by linarith only [hre.1, hq.2.1, hδ], by linarith only [hre.2, hqx2, hδ]⟩
      have hc0 : 0 < ‖c‖ := by
        have := norm_sub_norm_le q c; rw [norm_sub_rev] at this
        linarith only [hq1, this, hδ]
      exact div_pos (by norm_num; linarith only [hcre]) (sq_pos_of_pos hc0)
    have hlow := witness_macroscopic_lower hq hδ hud (hzero ▸ htrap0)
    rw [hulen] at hlow
    exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hlow
  · rw [not_lt] at hδ
    have hpow : ‖q‖⁻¹ ^ d ≤ 1 :=
      pow_le_one₀ (inv_nonneg.mpr (by linarith only [hq1])) (inv_le_one_of_one_le₀ hq1.le)
    nlinarith only [hδ, hpow]

/-- Supercriticality `‖q_*‖ > √2`, zero planar Lebesgue measure `volume(E(q_*, 2)) = 0`, and
uncountability of the set of marked-point addresses of `2 q_*` in `E(q_*, 3)`. -/
theorem witnessRoot_supercritical_zero_area_and_uncountable_addresses
    (q : ℂ) (hq : IsWitnessRoot q) :
    Real.sqrt 2 < ‖q‖ ∧
    MeasureTheory.volume (collinearAttractor q 2) = 0 ∧
    ¬ Set.Countable {t : ℕ → ℤ | (∀ k : ℕ, t k ∈ collinearDigits 3) ∧
      HasSum (fun k : ℕ => (t k : ℂ) * q⁻¹ ^ k) (2 * q)} := by
  obtain ⟨_, _, _, _, _, hmq2_lo, _, hmq_lo, _⟩ := witnessRoot_ball hq
  obtain ⟨_, hfixA, hfixB, _, _, _⟩ := witness_bicycle_identities hq
  have hq1 : 1 < ‖q‖ := by linarith only [hmq_lo]
  have hsqrt2 : Real.sqrt 2 < ‖q‖ :=
    (witnessPoly_irreducible_and_spectrum.2.2.2.2.2.2 q hq).2.2.2.2.1
  have hP0_d : ∀ d ∈ prefW, d ∈ diffDigits 2 := by
    intro d hd; simp only [prefW, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> (unfold diffDigits; norm_num)
  have hA_d : ∀ d ∈ loopA, d ∈ diffDigits 2 := by
    intro d hd; simp only [loopA, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> (unfold diffDigits; norm_num)
  have hB_d : ∀ d ∈ loopB, d ∈ diffDigits 2 := by
    intro d hd; simp only [loopB, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold diffDigits; norm_num)
  have hunc := bicycle_addresses_uncountable hq1 (by norm_num : 2 ≤ 2) prefW loopA loopB
    hP0_d hA_d hB_d (by simp [loopA]) (by simp [loopB]) (by simp [loopA, loopB]) hfixA hfixB
  refine ⟨hsqrt2, ?_, hunc⟩
  let R : ℝ := (2 : ℝ) / (1 - ‖q‖⁻¹)
  have hR_pos : 0 < R := div_pos two_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq1))
  let words : ℕ → Finset (List ℤ) := fun k =>
    Nat.rec {[]} (fun _ S => S.image (fun w => (-1 : ℤ) :: w) ∪ S.image (fun w => (1 : ℤ) :: w)) k
  have hcard_le : ∀ k : ℕ, (words k).card ≤ 2 ^ k := by
    intro k
    induction k with
    | zero => simp [words]
    | succ k ih =>
        refine (Finset.card_union_le _ _).trans ?_
        have h1 : ((words k).image (fun w => (-1 : ℤ) :: w)).card ≤ 2 ^ k :=
          Finset.card_image_le.trans ih
        have h2 : ((words k).image (fun w => (1 : ℤ) :: w)).card ≤ 2 ^ k :=
          Finset.card_image_le.trans ih
        calc ((words k).image (fun w => (-1 : ℤ) :: w)).card +
              ((words k).image (fun w => (1 : ℤ) :: w)).card
            ≤ 2 ^ k + 2 ^ k := add_le_add h1 h2
          _ = 2 ^ (k + 1) := by ring
  have hcover : ∀ k : ℕ, collinearAttractor q 2 ⊆
      ⋃ w ∈ words k, Metric.closedBall (cylinderMap q w 0) (R * ‖q‖⁻¹ ^ k) := by
    intro k
    induction k with
    | zero =>
        intro z hz
        refine Set.mem_iUnion₂.mpr ⟨[], by simp [words], ?_⟩
        simp only [Metric.mem_closedBall, pow_zero, mul_one]
        change dist z 0 ≤ R
        rw [dist_zero_right]
        simpa only [R, Nat.cast_ofNat] using collinearAttractor_norm_le hq1 hz
    | succ k ih =>
        intro z hz
        rcases (collinearAttractor_selfSimilar hq1 2 z).mp hz with ⟨t0, ⟨j, hj, rfl⟩, y, hy, rfl⟩
        rcases Set.mem_iUnion₂.mp (ih hy) with ⟨u, hu, hyb⟩
        rw [Metric.mem_closedBall] at hyb
        have hj01 : j = 0 ∨ j = 1 := by omega
        rcases hj01 with rfl | rfl
        · refine Set.mem_iUnion₂.mpr ⟨(-1 : ℤ) :: u,
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu), ?_⟩
          rw [Metric.mem_closedBall]
          have hdist : dist (((-(2 : ℕ) + 1 + 2 * ((0 : ℕ) : ℤ) : ℤ) : ℂ) + q⁻¹ * y)
              (cylinderMap q ((-1 : ℤ) :: u) 0) = ‖q‖⁻¹ * dist y (cylinderMap q u 0) := by
            rw [dist_eq_norm, dist_eq_norm]
            change ‖(((-(2 : ℕ) + 1 + 2 * ((0 : ℕ) : ℤ) : ℤ) : ℂ) + q⁻¹ * y) -
              (((-1 : ℤ) : ℂ) + q⁻¹ * cylinderMap q u 0)‖ = _
            have hsub : (((-(2 : ℕ) + 1 + 2 * ((0 : ℕ) : ℤ) : ℤ) : ℂ) + q⁻¹ * y) -
                (((-1 : ℤ) : ℂ) + q⁻¹ * cylinderMap q u 0) =
                q⁻¹ * (y - cylinderMap q u 0) := by push_cast; ring
            rw [hsub, norm_mul, norm_inv]
          rw [hdist, pow_succ']
          calc ‖q‖⁻¹ * dist y (cylinderMap q u 0)
              ≤ ‖q‖⁻¹ * (R * ‖q‖⁻¹ ^ k) :=
                mul_le_mul_of_nonneg_left hyb (inv_nonneg.mpr (by linarith only [hq1]))
            _ = R * (‖q‖⁻¹ * ‖q‖⁻¹ ^ k) := by ring
        · refine Set.mem_iUnion₂.mpr ⟨(1 : ℤ) :: u,
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu), ?_⟩
          rw [Metric.mem_closedBall]
          have hdist : dist (((-(2 : ℕ) + 1 + 2 * ((1 : ℕ) : ℤ) : ℤ) : ℂ) + q⁻¹ * y)
              (cylinderMap q ((1 : ℤ) :: u) 0) = ‖q‖⁻¹ * dist y (cylinderMap q u 0) := by
            rw [dist_eq_norm, dist_eq_norm]
            change ‖(((-(2 : ℕ) + 1 + 2 * ((1 : ℕ) : ℤ) : ℤ) : ℂ) + q⁻¹ * y) -
              (((1 : ℤ) : ℂ) + q⁻¹ * cylinderMap q u 0)‖ = _
            have hsub : (((-(2 : ℕ) + 1 + 2 * ((1 : ℕ) : ℤ) : ℤ) : ℂ) + q⁻¹ * y) -
                (((1 : ℤ) : ℂ) + q⁻¹ * cylinderMap q u 0) =
                q⁻¹ * (y - cylinderMap q u 0) := by push_cast; ring
            rw [hsub, norm_mul, norm_inv]
          rw [hdist, pow_succ']
          calc ‖q‖⁻¹ * dist y (cylinderMap q u 0)
              ≤ ‖q‖⁻¹ * (R * ‖q‖⁻¹ ^ k) :=
                mul_le_mul_of_nonneg_left hyb (inv_nonneg.mpr (by linarith only [hq1]))
            _ = R * (‖q‖⁻¹ * ‖q‖⁻¹ ^ k) := by ring
  set r : ℝ := 2 / ‖q‖ ^ 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one (by linarith only [hmq2_lo])).mpr (by linarith only [hmq2_lo])
  have hvol_le : ∀ k : ℕ, MeasureTheory.volume (collinearAttractor q 2) ≤
      ENNReal.ofReal (4 * R ^ 2 * r ^ k) := by
    intro k
    refine (MeasureTheory.measure_mono (hcover k)).trans ?_
    refine (MeasureTheory.measure_biUnion_finset_le (words k) _).trans ?_
    set sk : ℝ := R * ‖q‖⁻¹ ^ k
    have hsk : 0 ≤ sk := by positivity
    have hball : ∀ a : ℂ,
        MeasureTheory.volume (Metric.closedBall a sk) ≤ ENNReal.ofReal (4 * sk ^ 2) := fun a => by
      let box : Set (ℝ × ℝ) := Set.Icc (a.re - sk) (a.re + sk) ×ˢ Set.Icc (a.im - sk) (a.im + sk)
      have hsub : Metric.closedBall a sk ⊆ Complex.measurableEquivRealProd ⁻¹' box := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        have h1 : |z.re - a.re| ≤ sk := by
          have hr : |z.re - a.re| ≤ ‖z - a‖ := by
            rw [← Complex.sub_re]; exact Complex.abs_re_le_norm (z - a)
          exact hr.trans hz
        have h2 : |z.im - a.im| ≤ sk := by
          have hi : |z.im - a.im| ≤ ‖z - a‖ := by
            rw [← Complex.sub_im]; exact Complex.abs_im_le_norm (z - a)
          exact hi.trans hz
        rcases abs_le.mp h1 with ⟨h1a, h1b⟩
        rcases abs_le.mp h2 with ⟨h2a, h2b⟩
        change (z.re ∈ Set.Icc (a.re - sk) (a.re + sk)) ∧ (z.im ∈ Set.Icc (a.im - sk) (a.im + sk))
        exact ⟨⟨by linarith only [h1a], by linarith only [h1b]⟩,
          ⟨by linarith only [h2a], by linarith only [h2b]⟩⟩
      have hmb : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
      calc MeasureTheory.volume (Metric.closedBall a sk)
          ≤ MeasureTheory.volume (Complex.measurableEquivRealProd ⁻¹' box) :=
            MeasureTheory.measure_mono hsub
        _ = MeasureTheory.volume box :=
            Complex.volume_preserving_equiv_real_prod.measure_preimage hmb.nullMeasurableSet
        _ = ENNReal.ofReal (4 * sk ^ 2) := by
            simp only [box, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
              Real.volume_Icc]
            rw [show a.re + sk - (a.re - sk) = 2 * sk by ring,
              show a.im + sk - (a.im - sk) = 2 * sk by ring,
              ← ENNReal.ofReal_mul (by positivity), show 2 * sk * (2 * sk) = 4 * sk ^ 2 by ring]
    have hsum : (∑ i ∈ words k, MeasureTheory.volume (Metric.closedBall (cylinderMap q i 0) sk)) ≤
        ((words k).card : ENNReal) * ENNReal.ofReal (4 * sk ^ 2) := by
      refine (Finset.sum_le_sum (fun w _ => hball (cylinderMap q w 0))).trans ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    have hcard_enn : ((words k).card : ENNReal) ≤ ENNReal.ofReal ((2 : ℝ) ^ k) := by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      exact_mod_cast hcard_le k
    refine hsum.trans ((mul_le_mul_of_nonneg_right hcard_enn bot_le).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp only [sk, r, div_pow, mul_pow, inv_pow]
    have hq2ne : (‖q‖ ^ 2) ^ k ≠ 0 := pow_ne_zero k (by linarith only [hmq2_lo])
    have hp : (‖q‖ ^ k) ^ 2 = (‖q‖ ^ 2) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
    rw [hp]
    field_simp [hq2ne]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)) bot_le
  have hεR : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hCpos : 0 < 4 * R ^ 2 := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hεR hCpos) hr1
  rw [zero_add]
  refine (hvol_le k).trans ?_
  have hlt : 4 * R ^ 2 * r ^ k ≤ (ε : ℝ) := by
    have := mul_lt_mul_of_pos_left hk hCpos
    rw [mul_div_cancel₀ _ hCpos.ne'] at this
    exact this.le
  exact (ENNReal.ofReal_le_ofReal hlt).trans (le_of_eq ENNReal.ofReal_coe_nnreal)

private theorem neg_digits_iff (m : ℕ) (t : ℤ) :
    -t ∈ collinearDigits m ↔ t ∈ collinearDigits m := by
  suffices h : ∀ x : ℤ, x ∈ collinearDigits m → -x ∈ collinearDigits m from
    ⟨fun ht => by simpa using h (-t) ht, h t⟩
  rintro x ⟨j, hj, rfl⟩
  exact ⟨m - 1 - j, by omega, by omega⟩

private theorem symmetry_neg_conj (n : ℕ) (c : ℂ) :
    (-c ∈ connectednessLocus n ↔ c ∈ connectednessLocus n) ∧
    (starRingEnd ℂ c ∈ connectednessLocus n ↔ c ∈ connectednessLocus n) ∧
    (-c ∈ canonicalLens n ↔ c ∈ canonicalLens n) ∧
    (starRingEnd ℂ c ∈ canonicalLens n ↔ c ∈ canonicalLens n) ∧
    (∀ k : ℕ, IsCapturedAtDepth n (-c) k ↔ IsCapturedAtDepth n c k) ∧
    (∀ k : ℕ, IsCapturedAtDepth n (starRingEnd ℂ c) k ↔ IsCapturedAtDepth n c k) ∧
    (-c ∈ uncapturedSet n ↔ c ∈ uncapturedSet n) ∧
    (starRingEnd ℂ c ∈ uncapturedSet n ↔ c ∈ uncapturedSet n) := by
  have hE_neg : collinearAttractor (-c) n = collinearAttractor c n := by
    ext z
    constructor <;> rintro ⟨t, ht, hsum⟩
    · refine ⟨fun k => (-1) ^ k * t k, fun k => ?_, ?_⟩
      · rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
        · simpa [pow_mul] using ht (2 * j)
        · simpa [pow_add, pow_mul, neg_digits_iff] using ht (2 * j + 1)
      · refine hsum.congr_fun (fun k => ?_)
        rw [inv_neg, neg_eq_neg_one_mul (c⁻¹), mul_pow]
        push_cast; ring
    · refine ⟨fun k => (-1) ^ k * t k, fun k => ?_, ?_⟩
      · rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
        · simpa [pow_mul] using ht (2 * j)
        · simpa [pow_add, pow_mul, neg_digits_iff] using ht (2 * j + 1)
      · refine hsum.congr_fun (fun k => ?_)
        rw [inv_neg, neg_eq_neg_one_mul (c⁻¹), mul_pow]
        push_cast
        have h1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
        calc (-1 : ℂ) ^ k * (t k : ℂ) * ((-1 : ℂ) ^ k * c⁻¹ ^ k)
            = (-1 : ℂ) ^ k * (-1 : ℂ) ^ k * ((t k : ℂ) * c⁻¹ ^ k) := by ring
          _ = (t k : ℂ) * c⁻¹ ^ k := by rw [h1, one_mul]
  have hE_conj : collinearAttractor (starRingEnd ℂ c) n =
      (starRingEnd ℂ) '' collinearAttractor c n := by
    ext z
    have hcont : Continuous (starRingEnd ℂ) := Complex.continuous_conj
    constructor
    · rintro ⟨t, ht, hsum⟩
      refine ⟨starRingEnd ℂ z, ⟨t, ht, ?_⟩, by simp⟩
      have h1 : HasSum (fun k : ℕ => starRingEnd ℂ ((t k : ℂ) * (starRingEnd ℂ c)⁻¹ ^ k))
          (starRingEnd ℂ z) := Complex.conjCLE.toContinuousLinearMap.hasSum hsum
      refine h1.congr_fun (fun k => ?_)
      simp
    · rintro ⟨w, ⟨t, ht, hsum⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      have h1 : HasSum (fun k : ℕ => starRingEnd ℂ ((t k : ℂ) * c⁻¹ ^ k))
          (starRingEnd ℂ w) := Complex.conjCLE.toContinuousLinearMap.hasSum hsum
      exact h1.congr_fun (fun k => by simp)
  have hM_neg : -c ∈ connectednessLocus n ↔ c ∈ connectednessLocus n := by
    simp [connectednessLocus, norm_neg, hE_neg]
  have hM_conj : starRingEnd ℂ c ∈ connectednessLocus n ↔ c ∈ connectednessLocus n := by
    have hiff : IsConnected (collinearAttractor (starRingEnd ℂ c) n) ↔
        IsConnected (collinearAttractor c n) := by
      constructor
      · intro h
        have himg := h.image (starRingEnd ℂ) Complex.continuous_conj.continuousOn
        have heq : (starRingEnd ℂ) '' collinearAttractor (starRingEnd ℂ c) n =
            collinearAttractor c n := by
          rw [hE_conj, Set.image_image]; simp
        rwa [heq] at himg
      · intro h
        rw [hE_conj]
        exact h.image (starRingEnd ℂ) Complex.continuous_conj.continuousOn
    simp [connectednessLocus, hiff]
  have hX_neg : ∀ z : ℂ, -z ∈ canonicalLens n ↔ z ∈ canonicalLens n := fun z => by
    simp only [canonicalLens_quad_iff, norm_neg, Complex.neg_re, abs_neg]
  have hX_conj : ∀ z : ℂ, starRingEnd ℂ z ∈ canonicalLens n ↔ z ∈ canonicalLens n := fun z => by
    simp only [canonicalLens_quad_iff, RCLike.norm_conj, Complex.conj_re]
  have hcap_neg : ∀ z : ℂ, ∀ k : ℕ, IsCapturedAtDepth n (-z) k → IsCapturedAtDepth n z k := by
    intro z k ⟨hl, him, u, hlen, hu, w, hw, heq⟩
    let u' : List ℤ := (List.zipIdx u).map (fun p => (-1) ^ (p.2 + 1) * p.1)
    have hraw : ∀ l : List ℤ, ∀ m : ℕ, ∀ a : ℂ,
        rawBranchWord (-z) l ((-1) ^ m * a) =
          (-1) ^ (m + l.length) * rawBranchWord z
            ((List.zipIdx l).map (fun p => (-1) ^ (m + p.2) * p.1)) a := by
      intro l
      induction l with
      | nil => intro m a; simp [rawBranchWord]
      | cons t ts ih =>
          intro m a
          simp only [List.length_cons, List.zipIdx_cons, List.map_cons, add_zero]
          change rawBranchWord (-z) ts (-z * ((-1 : ℂ) ^ m * a - (t : ℂ))) =
            (-1 : ℂ) ^ (m + (ts.length + 1)) *
              rawBranchWord z ((List.zipIdx ts 1).map (fun p => (-1 : ℤ) ^ (m + p.2) * p.1))
                (z * (a - (((-1 : ℤ) ^ m * t : ℤ) : ℂ)))
          have hstep : -z * ((-1 : ℂ) ^ m * a - (t : ℂ)) =
              (-1 : ℂ) ^ (m + 1) * (z * (a - (((-1 : ℤ) ^ m * t : ℤ) : ℂ))) := by
            have : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; norm_num
            push_cast
            calc -z * ((-1 : ℂ) ^ m * a - (t : ℂ))
                = -z * ((-1 : ℂ) ^ m * a - ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (t : ℂ)) := by
                  rw [this, one_mul]
              _ = (-1 : ℂ) ^ (m + 1) * (z * (a - (-1 : ℂ) ^ m * (t : ℂ))) := by
                  rw [pow_succ]; ring
          rw [hstep, ih (m + 1)]
          have hmap : (List.zipIdx ts 1).map (fun p => (-1 : ℤ) ^ (m + p.2) * p.1) =
              (List.zipIdx ts).map (fun p => (-1 : ℤ) ^ (m + 1 + p.2) * p.1) := by
            rw [List.zipIdx_succ, List.map_map]
            refine List.map_congr_left (fun p _ => ?_)
            simp [show m + (p.2 + 1) = m + 1 + p.2 by omega]
          rw [hmap]
          congr 2; omega
    have hr1 := hraw u 1 (2 * z)
    have h2neg : (-1 : ℂ) ^ 1 * (2 * z) = 2 * -z := by ring
    have hu'_eq : (List.zipIdx u).map (fun p => (-1 : ℤ) ^ (1 + p.2) * p.1) = u' := by
      refine List.map_congr_left (fun p _ => by simp [add_comm])
    rw [h2neg, hu'_eq, heq] at hr1
    let w' : ℂ := (-1 : ℂ) ^ (u.length) * w
    have heq' : rawBranchWord z u' (2 * z) = 2 * z * w' := by
      have hmul := congrArg (fun x : ℂ => (-1 : ℂ) ^ (1 + u.length) * x) hr1
      have h1 : (-1 : ℂ) ^ (1 + u.length) * (-1 : ℂ) ^ (1 + u.length) = 1 := by
        rw [← mul_pow]; norm_num
      rw [← mul_assoc ((-1 : ℂ) ^ (1 + u.length)) ((-1 : ℂ) ^ (1 + u.length)), h1, one_mul] at hmul
      rw [← hmul]
      simp only [w', pow_add, pow_one]
      ring
    have hw' : w' ∈ canonicalTrap n z := by
      have hsgn : w' = w ∨ w' = -w := by
        rcases Nat.even_or_odd' u.length with ⟨j, hj | hj⟩
        · left; simp [w', hj, pow_mul]
        · right; simp [w', hj, pow_add, pow_mul]
      have hl1 : |coordL1 z w'| = |coordL1 (-z) w| := by
        rcases hsgn with hw1 | hw1 <;> rw [hw1] <;>
          simp only [coordL1, abs_div, Complex.neg_im, abs_neg]
        · rw [show (-z * w).im = -(z * w).im by rw [neg_mul, Complex.neg_im], abs_neg]
        · rw [show z * -w = -z * w by ring]
      have hl2 : |coordL2 z w'| = |coordL2 (-z) w| := by
        rcases hsgn with hw1 | hw1 <;> rw [hw1] <;>
          simp only [coordL2, abs_div, Complex.neg_im, abs_neg, neg_sq]
        · rw [show (z ^ 2 * -w).im = -(z ^ 2 * w).im by rw [mul_neg, Complex.neg_im], abs_neg]
      refine ⟨by rw [hl2]; exact hw.1, ?_⟩
      rw [hl1]
      simpa only [Complex.neg_re, abs_neg, norm_neg] using hw.2
    refine ⟨(hX_neg z).mp hl, fun h => him (by simp [h]), u', by simp [u', hlen], ?_,
      w', hw', heq'⟩
    have hmem_zip : ∀ (l : List ℤ) (m : ℕ) (p : ℤ × ℕ), p ∈ List.zipIdx l m → p.1 ∈ l := by
      intro l
      induction l with
      | nil => intro _ _ h; simp at h
      | cons a as ih =>
          intro m p hp
          simp only [List.zipIdx_cons, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (ih (m + 1) p hp)
    intro t ht
    rcases List.mem_map.mp ht with ⟨⟨x, idx⟩, hx, rfl⟩
    have hxm : x ∈ u := hmem_zip u 0 (x, idx) hx
    rcases Nat.even_or_odd' (idx + 1) with ⟨j, hev | hod⟩
    · rw [hev]; simpa [pow_mul] using hu x hxm
    · rw [hod]; simpa [pow_add, pow_mul, neg_digits_iff] using hu x hxm
  have hcap_conj : ∀ z : ℂ, ∀ k : ℕ,
      IsCapturedAtDepth n (starRingEnd ℂ z) k → IsCapturedAtDepth n z k := by
    intro z k ⟨hl, him, u, hlen, hu, w, hw, heq⟩
    have hraw_c : ∀ l : List ℤ, ∀ a : ℂ,
        rawBranchWord (starRingEnd ℂ z) l (starRingEnd ℂ a) =
          starRingEnd ℂ (rawBranchWord z l a) := by
      intro l
      induction l with
      | nil => intro a; rfl
      | cons t ts ih =>
          intro a
          change rawBranchWord (starRingEnd ℂ z) ts
            (starRingEnd ℂ z * (starRingEnd ℂ a - (t : ℂ))) =
            starRingEnd ℂ (rawBranchWord z ts (z * (a - (t : ℂ))))
          have : starRingEnd ℂ z * (starRingEnd ℂ a - (t : ℂ)) =
              starRingEnd ℂ (z * (a - (t : ℂ))) := by simp
          rw [this, ih]
    have h2 : (2 : ℂ) * starRingEnd ℂ z = starRingEnd ℂ (2 * z) := by rw [map_mul, map_ofNat]
    rw [h2, hraw_c] at heq
    have heq' : rawBranchWord z u (2 * z) = 2 * z * starRingEnd ℂ w := by
      have := congrArg (starRingEnd ℂ) heq
      simpa using this
    have hw' : starRingEnd ℂ w ∈ canonicalTrap n z := by
      have hl1 : coordL1 z (starRingEnd ℂ w) = coordL1 (starRingEnd ℂ z) w := by
        have : (starRingEnd ℂ z * w).im = -(z * starRingEnd ℂ w).im := by
          have := Complex.conj_im (z * starRingEnd ℂ w)
          simpa using this
        rw [coordL1, coordL1, this, Complex.conj_im, neg_div_neg_eq]
      have hl2 : coordL2 z (starRingEnd ℂ w) = coordL2 (starRingEnd ℂ z) w := by
        have : ((starRingEnd ℂ z) ^ 2 * w).im = -(z ^ 2 * starRingEnd ℂ w).im := by
          have := Complex.conj_im (z ^ 2 * starRingEnd ℂ w)
          simpa using this
        rw [coordL2, coordL2, this, Complex.conj_im, neg_div_neg_eq]
      refine ⟨by rw [hl2]; exact hw.1, ?_⟩
      rw [hl1]
      simpa [RCLike.norm_conj, Complex.conj_re] using hw.2
    exact ⟨(hX_conj z).mp hl, fun h => him (by simp [h]), u, hlen, hu,
      starRingEnd ℂ w, hw', heq'⟩
  have hcni : ∀ k : ℕ, IsCapturedAtDepth n (-c) k ↔ IsCapturedAtDepth n c k :=
    fun k => ⟨hcap_neg c k, fun h => by simpa using hcap_neg (-c) k (by simpa using h)⟩
  have hcci : ∀ k : ℕ, IsCapturedAtDepth n (starRingEnd ℂ c) k ↔ IsCapturedAtDepth n c k :=
    fun k => ⟨hcap_conj c k,
      fun h => by simpa using hcap_conj (starRingEnd ℂ c) k (by simpa using h)⟩
  have hr_neg : -c ∈ Set.range Complex.ofReal ↔ c ∈ Set.range Complex.ofReal := by
    rw [mem_range_ofReal_iff, mem_range_ofReal_iff, Complex.neg_im, neg_eq_zero]
  have hr_conj : starRingEnd ℂ c ∈ Set.range Complex.ofReal ↔ c ∈ Set.range Complex.ofReal := by
    rw [mem_range_ofReal_iff, mem_range_ofReal_iff, Complex.conj_im, neg_eq_zero]
  exact ⟨hM_neg, hM_conj, hX_neg c, hX_conj c, hcni, hcci,
    by simp [uncapturedSet, capturedSet, hM_neg, hX_neg, hcni, hr_neg],
    by simp [uncapturedSet, capturedSet, hM_conj, hX_conj, hcci, hr_conj]⟩

/-- Fourfold symmetry orbit `{q_*, -q_*, conj(q_*), -conj(q_*)} ⊆ Upsilon_2 ∩ interior(M_2)`:
four distinct degree-`6` non-complex-Pisot points in `Upsilon_2 ∩ interior(M_2)`, each isolated in
`Upsilon_2` with punctured disk `0 < ‖c - w‖ < 10^{-9}` captured into `Theta_fin(2)` and obeying
`|kappa_2(c) - log(1 / ‖c - w‖) / log ‖w‖| ≤ 12`. -/
theorem uncapturedSet_two_fourfold_orbit (q : ℂ) (hq : IsWitnessRoot q) :
    let O : Finset ℂ := {q, -q, starRingEnd ℂ q, -starRingEnd ℂ q}
    O.card = 4 ∧
    (O : Set ℂ) ⊆ uncapturedSet 2 ∩ interior (connectednessLocus 2) ∧
    ∀ w ∈ O, ¬ IsComplexPisot w ∧
      Metric.ball w ((10 : ℝ)⁻¹ ^ 9) ∩ uncapturedSet 2 = {w} ∧
      ∀ c : ℂ, 0 < ‖c - w‖ → ‖c - w‖ < (10 : ℝ)⁻¹ ^ 9 →
        c ∈ capturedSet 2 ∧
        |(captureDepth 2 c : ℝ) - Real.log (1 / ‖c - w‖) / Real.log ‖w‖| ≤ 12 := by
  intro O
  obtain ⟨hcap_q, hball_q, hiso_q, hmem_q⟩ := witnessRoot_punctured_disk_capture_and_log_depth q hq
  have hspec := witnessPoly_irreducible_and_spectrum.2.2.2.2.2.2 q hq
  have hre : 0 < q.re := hq.2.1
  have him : 0 < q.im := by linarith only [hq.2.2]
  have hcard : O.card = 4 := by
    simp only [O]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      intro h; have := congrArg Complex.re h; simp at this; linarith only [this, hre]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := congrArg Complex.re h; simp at this; linarith only [this, hre]
      · have := congrArg Complex.im h; simp at this; linarith only [this, him]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := congrArg Complex.re h; simp at this; linarith only [this, hre]
      · have := congrArg Complex.im h; simp at this; linarith only [this, him]
      · have := congrArg Complex.re h; simp at this; linarith only [this, hre]
  have hlift_neg : ∀ w : ℂ,
      w ∈ uncapturedSet 2 ∩ interior (connectednessLocus 2) →
      ¬ IsComplexPisot w →
      (∀ c : ℂ, 0 < ‖c - w‖ → ‖c - w‖ < (10 : ℝ)⁻¹ ^ 9 →
        c ∈ capturedSet 2 ∧
        |(captureDepth 2 c : ℝ) - Real.log (1 / ‖c - w‖) / Real.log ‖w‖| ≤ 12) →
      (-w ∈ uncapturedSet 2 ∩ interior (connectednessLocus 2)) ∧
      ¬ IsComplexPisot (-w) ∧
      Metric.ball (-w) ((10 : ℝ)⁻¹ ^ 9) ∩ uncapturedSet 2 = {-w} ∧
      ∀ c : ℂ, 0 < ‖c - -w‖ → ‖c - -w‖ < (10 : ℝ)⁻¹ ^ 9 →
        c ∈ capturedSet 2 ∧
        |(captureDepth 2 c : ℝ) - Real.log (1 / ‖c - -w‖) / Real.log ‖-w‖| ≤ 12 := by
    intro w hw hnp hcw
    have hups : -w ∈ uncapturedSet 2 := (symmetry_neg_conj 2 w).2.2.2.2.2.2.1.mpr hw.1
    have hcap' : ∀ c : ℂ, 0 < ‖c - -w‖ → ‖c - -w‖ < (10 : ℝ)⁻¹ ^ 9 →
        c ∈ capturedSet 2 ∧
        |(captureDepth 2 c : ℝ) - Real.log (1 / ‖c - -w‖) / Real.log ‖-w‖| ≤ 12 := by
      intro c h0 hlt
      have hn : ‖-c - w‖ = ‖c - -w‖ := by
        rw [show -c - w = -(c - -w) by ring, norm_neg]
      rcases hcw (-c) (by rwa [hn]) (by rwa [hn]) with ⟨⟨k, hk⟩, hbd⟩
      have hsym := fun j => (symmetry_neg_conj 2 c).2.2.2.2.1 j
      have hcd : captureDepth 2 (-c) = captureDepth 2 c := by
        simp only [captureDepth, hsym]
      rw [hcd, hn, ← norm_neg w] at hbd
      exact ⟨⟨k, (hsym k).mp hk⟩, hbd⟩
    have hball : Metric.ball (-w) ((10 : ℝ)⁻¹ ^ 9) ⊆ connectednessLocus 2 := by
      intro c hc
      by_cases he : c = -w
      · rw [he]; exact hups.1.1
      · exact interior_subset
          ((canonicalLens_eq_and_capturedSet_open_subset_interior 2 (by norm_num)).2.2.2.2
            (hcap' c (norm_pos_iff.mpr (sub_ne_zero.mpr he))
              (by simpa [Metric.mem_ball, dist_eq_norm] using hc)).1).1
    have hint : -w ∈ interior (connectednessLocus 2) :=
      mem_interior.mpr ⟨_, hball, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
    have hiso : Metric.ball (-w) ((10 : ℝ)⁻¹ ^ 9) ∩ uncapturedSet 2 = {-w} := by
      ext c
      simp only [Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, Set.mem_singleton_iff]
      refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => by subst h; exact ⟨by norm_num, hups⟩⟩
      by_contra hne
      exact h2.2 (Or.inl (hcap' c (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) h1).1)
    have hnp' : ¬ IsComplexPisot (-w) := by
      intro hp
      refine hnp ⟨fun hr => hp.1 (by rcases hr with ⟨x, rfl⟩; exact ⟨-x, by simp⟩),
        by simpa using hp.2.1.neg, by simpa using hp.2.2.1, ?_⟩
      intro z hz hzw hzb
      have hneg_root : Polynomial.aeval (-z) (minpoly ℤ (-w)) = 0 := by
        let P : Polynomial ℤ := (minpoly ℤ (-w)).comp (-Polynomial.X)
        have hPw : Polynomial.aeval w P = 0 := by
          simp [P, Polynomial.aeval_comp]
        have hdvd : minpoly ℤ w ∣ P :=
          minpoly_int_dvd (by simpa using hp.2.1.neg) hPw
        let Q : Polynomial ℤ := (minpoly ℤ w).comp (-Polynomial.X)
        have hQnw : Polynomial.aeval (-w) Q = 0 := by simp [Q, Polynomial.aeval_comp]
        have hdvd2 : minpoly ℤ (-w) ∣ Q := minpoly_int_dvd hp.2.1 hQnw
        have hdegP : P.natDegree = (minpoly ℤ (-w)).natDegree := by
          simp [P, Polynomial.natDegree_comp]
        have hdegQ : Q.natDegree = (minpoly ℤ w).natDegree := by
          simp [Q, Polynomial.natDegree_comp]
        have hm1 := minpoly.monic (by simpa using hp.2.1.neg : IsIntegral ℤ w)
        have hm2 := minpoly.monic hp.2.1
        have hdeq : (minpoly ℤ (-w)).natDegree = Q.natDegree := by
          have hle1 := Polynomial.natDegree_le_of_dvd hdvd (fun h0 => hm2.ne_zero (by
            have := congrArg (fun R : Polynomial ℤ => R.comp (-Polynomial.X)) h0
            simpa [P, Polynomial.comp_assoc] using this))
          have hle2 := Polynomial.natDegree_le_of_dvd hdvd2 (fun h0 => hm1.ne_zero (by
            have := congrArg (fun R : Polynomial ℤ => R.comp (-Polynomial.X)) h0
            simpa [Q, Polynomial.comp_assoc] using this))
          omega
        rcases hdvd2 with ⟨u, hu⟩
        have hu0 : u ≠ 0 := fun h0 => by
          have := congrArg Polynomial.natDegree hu
          rw [h0, mul_zero, Polynomial.natDegree_zero, ← hdeq] at this
          have h1 := minpoly.natDegree_pos hp.2.1; omega
        have hud : u.natDegree = 0 := by
          have := congrArg Polynomial.natDegree hu
          rw [Polynomial.natDegree_mul hm2.ne_zero hu0, ← hdeq] at this; omega
        have hQnz : Polynomial.aeval (-z) Q = 0 := by simp [Q, Polynomial.aeval_comp, hz]
        rw [hu, Polynomial.eq_C_of_natDegree_eq_zero hud, map_mul] at hQnz
        have huc : (u.coeff 0 : ℂ) ≠ 0 := by
          have : u.coeff 0 ≠ 0 := fun h0 => hu0 (by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hud, h0, map_zero])
          exact_mod_cast this
        exact (mul_eq_zero.mp hQnz).resolve_right (by simpa using huc)
      have := hp.2.2.2 (-z) hneg_root (fun h => hzw (neg_inj.mp h))
        (fun h => hzb (neg_inj.mp (by simpa using h)))
      rwa [norm_neg] at this
    exact ⟨⟨hups, hint⟩, hnp', hiso, hcap'⟩
  have hconj_all : (starRingEnd ℂ q ∈ uncapturedSet 2 ∩ interior (connectednessLocus 2)) ∧
      ¬ IsComplexPisot (starRingEnd ℂ q) ∧
      Metric.ball (starRingEnd ℂ q) ((10 : ℝ)⁻¹ ^ 9) ∩ uncapturedSet 2 = {starRingEnd ℂ q} ∧
      ∀ c : ℂ, 0 < ‖c - starRingEnd ℂ q‖ → ‖c - starRingEnd ℂ q‖ < (10 : ℝ)⁻¹ ^ 9 →
        c ∈ capturedSet 2 ∧
        |(captureDepth 2 c : ℝ) -
          Real.log (1 / ‖c - starRingEnd ℂ q‖) / Real.log ‖starRingEnd ℂ q‖| ≤ 12 := by
    have hups : starRingEnd ℂ q ∈ uncapturedSet 2 :=
      (symmetry_neg_conj 2 q).2.2.2.2.2.2.2.mpr hmem_q.1
    have hcap' : ∀ c : ℂ, 0 < ‖c - starRingEnd ℂ q‖ → ‖c - starRingEnd ℂ q‖ < (10 : ℝ)⁻¹ ^ 9 →
        c ∈ capturedSet 2 ∧
        |(captureDepth 2 c : ℝ) -
          Real.log (1 / ‖c - starRingEnd ℂ q‖) / Real.log ‖starRingEnd ℂ q‖| ≤ 12 := by
      intro c h0 hlt
      have hn : ‖starRingEnd ℂ c - q‖ = ‖c - starRingEnd ℂ q‖ := by
        have : starRingEnd ℂ (c - starRingEnd ℂ q) = starRingEnd ℂ c - q := by simp
        rw [← this, RCLike.norm_conj]
      rcases hcap_q (starRingEnd ℂ c) (by rwa [hn]) (by rwa [hn]) with ⟨⟨k, hk⟩, hbd⟩
      have hsym := fun j => (symmetry_neg_conj 2 c).2.2.2.2.2.1 j
      have hcd : captureDepth 2 (starRingEnd ℂ c) = captureDepth 2 c := by
        simp only [captureDepth, hsym]
      rw [hcd, hn, ← RCLike.norm_conj q] at hbd
      exact ⟨⟨k, (hsym k).mp hk⟩, hbd⟩
    have hball : Metric.ball (starRingEnd ℂ q) ((10 : ℝ)⁻¹ ^ 9) ⊆ connectednessLocus 2 := by
      intro c hc
      by_cases he : c = starRingEnd ℂ q
      · rw [he]; exact hups.1.1
      · exact interior_subset
          ((canonicalLens_eq_and_capturedSet_open_subset_interior 2 (by norm_num)).2.2.2.2
            (hcap' c (norm_pos_iff.mpr (sub_ne_zero.mpr he))
              (by simpa [Metric.mem_ball, dist_eq_norm] using hc)).1).1
    have hint : starRingEnd ℂ q ∈ interior (connectednessLocus 2) :=
      mem_interior.mpr ⟨_, hball, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
    have hiso : Metric.ball (starRingEnd ℂ q) ((10 : ℝ)⁻¹ ^ 9) ∩ uncapturedSet 2 =
        {starRingEnd ℂ q} := by
      ext c
      simp only [Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, Set.mem_singleton_iff]
      refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => by subst h; exact ⟨by norm_num, hups⟩⟩
      by_contra hne
      exact h2.2 (Or.inl (hcap' c (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) h1).1)
    have hint' : IsIntegral ℤ (starRingEnd ℂ q) :=
      ⟨witnessPoly, witnessPoly_monic_and_deg.1, aeval_witnessPoly_conj hq.1⟩
    have hmin_c : minpoly ℤ (starRingEnd ℂ q) = witnessPoly := by
      have hm_mon : (minpoly ℤ (starRingEnd ℂ q)).Monic := minpoly.monic hint'
      rcases minpoly_int_dvd hint' (aeval_witnessPoly_conj hq.1) with ⟨u, hu⟩
      rcases witnessPoly_irreducible.1.isUnit_or_isUnit hu with h1 | h2
      · exfalso
        have hle := Polynomial.eq_one_of_monic_natDegree_zero hm_mon
          (Polynomial.natDegree_eq_zero_of_isUnit h1)
        have := minpoly.aeval ℤ (starRingEnd ℂ q); rw [hle, map_one] at this
        exact one_ne_zero this
      · have hd0 := Polynomial.natDegree_eq_zero_of_isUnit h2
        have hlc : u.leadingCoeff = 1 := by
          have := congrArg Polynomial.leadingCoeff hu
          rw [witnessPoly_monic_and_deg.1.leadingCoeff, Polynomial.leadingCoeff_mul,
            hm_mon.leadingCoeff, one_mul] at this
          exact this.symm
        have hu1 : u = 1 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
          rw [Polynomial.leadingCoeff, hd0] at hlc; simp [hlc]
        rw [hu, hu1, mul_one]
    have hnp' : ¬ IsComplexPisot (starRingEnd ℂ q) := by
      intro hp
      rcases hspec.2.2.2.2.2.2.2.1 with ⟨r1, hr1, hne1, hne2, hgt⟩
      rw [hspec.2.1] at hr1
      have := hp.2.2.2 r1 (by rwa [hmin_c]) hne2 (by simpa using hne1)
      linarith only [this, hgt]
    exact ⟨⟨hups, hint⟩, hnp', hiso, hcap'⟩
  have hneg_q := hlift_neg q hmem_q hspec.2.2.2.2.2.1 hcap_q
  have hneg_cq := hlift_neg (starRingEnd ℂ q) hconj_all.1 hconj_all.2.1 hconj_all.2.2.2
  clear hball_q
  refine ⟨hcard, ?_, ?_⟩
  · intro w hw
    simp only [O, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hmem_q
    · exact hneg_q.1
    · exact hconj_all.1
    · exact hneg_cq.1
  · intro w hw
    simp only [O, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨hspec.2.2.2.2.2.1, hiso_q, hcap_q⟩
    · exact ⟨hneg_q.2.1, hneg_q.2.2.1, hneg_q.2.2.2⟩
    · exact ⟨hconj_all.2.1, hconj_all.2.2.1, hconj_all.2.2.2⟩
    · exact ⟨hneg_cq.2.1, hneg_cq.2.2.1, hneg_cq.2.2.2⟩

/-- **Resolution of Four Subquestions of Espigule's Question 8.1 at `n = 2`**
(arXiv:2612.00498v1, Section 8, Question 8.1, p. 34, November 30, 2026; and Espigule-Juher,
arXiv:2603.07397v2, Section 7.4, p. 31, 2026):
1. `Upsilon_2 ∩ interior(M_2)` is non-empty (and has cardinality at least `4`);
2. points of `Upsilon_2 ∩ interior(M_2)` need **not** be complex Pisot numbers: the witness root
   `q_*` of the irreducible sextic `X^6 + 2 X^4 + X^3 + X^2 + 2` lies in
   `Upsilon_2 ∩ interior(M_2)`, is an algebraic integer of degree `6` and norm `2` that is not a
   complex Pisot number (and not an algebraic unit or all-conjugates-expanding), and satisfies
   `volume(E(q_*, 2)) = 0`;
3. `q_*` is isolated in `Upsilon_2`, with `B(q_*, 10^{-9}) ∩ Upsilon_2 = {q_*}`;
4. the capture depth `kappa_2` satisfies the exact logarithmic law
   `|kappa_2(c) - log(1 / ‖c - q_*‖) / log ‖q_*‖| ≤ 12` for all `0 < ‖c - q_*‖ < 10^{-9}`, yielding
   the exponential height-`1` root-separation bound `10^{-3} ‖q_*‖^{-d} ≤ ‖c - q_*‖`. -/
theorem arxiv_2612_00498_question_8_1_resolution :
    (uncapturedSet 2 ∩ interior (connectednessLocus 2)).Nonempty ∧
    ∃ q ∈ uncapturedSet 2 ∩ interior (connectednessLocus 2),
      IsWitnessRoot q ∧
      IsIntegral ℤ q ∧
      minpoly ℤ q = witnessPoly ∧
      (minpoly ℤ q).natDegree = 6 ∧
      ¬ IsComplexPisot q ∧
      Real.sqrt 2 < ‖q‖ ∧
      MeasureTheory.volume (collinearAttractor q 2) = 0 ∧
      Metric.ball q ((10 : ℝ)⁻¹ ^ 9) ∩ uncapturedSet 2 = {q} ∧
      (∀ c : ℂ, 0 < ‖c - q‖ → ‖c - q‖ < (10 : ℝ)⁻¹ ^ 9 →
        c ∈ capturedSet 2 ∧
        |(captureDepth 2 c : ℝ) - Real.log (1 / ‖c - q‖) / Real.log ‖q‖| ≤ 12) ∧
      (∀ d : ℕ, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree = d →
        (∀ j : ℕ, |P.coeff j| ≤ 1) → ∀ c : ℂ, Polynomial.aeval c P = 0 →
          (1 / 1000 : ℝ) * ‖q‖⁻¹ ^ d ≤ ‖c - q‖) := by
  obtain ⟨_, hdeg, _, _, _, ⟨q, hq, _⟩, hspec⟩ := witnessPoly_irreducible_and_spectrum
  obtain ⟨hint, hmin, _, _, hsqrt2, hnp, _, _, _⟩ := hspec q hq
  obtain ⟨hcap, _, hiso, hmem⟩ := witnessRoot_punctured_disk_capture_and_log_depth q hq
  obtain ⟨_, hvol, _⟩ := witnessRoot_supercritical_zero_area_and_uncountable_addresses q hq
  exact ⟨⟨q, hmem⟩, q, hmem, hq, hint, hmin, hmin.symm ▸ hdeg, hnp, hsqrt2, hvol, hiso, hcap,
    witnessRoot_height_one_root_separation q hq⟩

end Arxiv261200498

end
