module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

namespace Arxiv261200498

def collinearDigits (m : ℕ) : Set ℤ :=
  {t : ℤ | ∃ j : ℕ, j < m ∧ t = -(m : ℤ) + 1 + 2 * (j : ℤ)}

def diffDigits (n : ℕ) : Set ℤ :=
  {d : ℤ | |d| ≤ (n : ℤ) - 1}

def collinearAttractor (c : ℂ) (m : ℕ) : Set ℂ :=
  {z : ℂ | ∃ t : ℕ → ℤ, (∀ k : ℕ, t k ∈ collinearDigits m) ∧
    HasSum (fun k : ℕ => (t k : ℂ) * c⁻¹ ^ k) z}

def normDiffAttractor (c : ℂ) (n : ℕ) : Set ℂ :=
  {w : ℂ | ∃ e : ℕ → ℤ, (∀ k : ℕ, e k ∈ diffDigits n) ∧
    HasSum (fun k : ℕ => (e k : ℂ) * c⁻¹ ^ (k + 1)) w}

def connectednessLocus (n : ℕ) : Set ℂ :=
  {c : ℂ | 1 < ‖c‖ ∧ IsConnected (collinearAttractor c n)}

def canonicalLens (n : ℕ) : Set ℂ :=
  {c : ℂ | 1 < ‖c‖ ∧ ‖c - 1‖ < Real.sqrt (2 * (n : ℝ)) ∧ ‖c + 1‖ < Real.sqrt (2 * (n : ℝ))}

noncomputable def coordL1 (c w : ℂ) : ℝ :=
  (c * w).im / c.im

noncomputable def coordL2 (c w : ℂ) : ℝ :=
  (c ^ 2 * w).im / c.im

def canonicalTrap (n : ℕ) (c : ℂ) : Set ℂ :=
  {w : ℂ | |coordL2 c w| < (n : ℝ) - 1 / 2 ∧
    |coordL1 c w| < ((n : ℝ) - 1 / 2 - |c.re|) / ‖c‖ ^ 2}

def canonicalParallelogram (n : ℕ) (c : ℂ) : Set ℂ :=
  {z : ℂ | ∃ w ∈ canonicalTrap n c, z = 2 * c * w}

def rawBranchWord (c : ℂ) (u : List ℤ) (z : ℂ) : ℂ :=
  u.foldl (fun acc t => c * (acc - (t : ℂ))) z

def invBranchWord (c : ℂ) (u : List ℤ) (w : ℂ) : ℂ :=
  u.foldl (fun acc e => c * acc - (e : ℂ)) w

def IsCapturedAtDepth (n : ℕ) (c : ℂ) (k : ℕ) : Prop :=
  c ∈ canonicalLens n ∧ c.im ≠ 0 ∧ ∃ u : List ℤ, u.length = k ∧
    (∀ t ∈ u, t ∈ collinearDigits (2 * n - 1)) ∧
    rawBranchWord c u (2 * c) ∈ canonicalParallelogram n c

def capturedSet (n : ℕ) : Set ℂ :=
  {c : ℂ | ∃ k : ℕ, IsCapturedAtDepth n c k}

noncomputable def captureDepth (n : ℕ) (c : ℂ) : ℕ :=
  sInf {k : ℕ | IsCapturedAtDepth n c k}

def uncapturedSet (n : ℕ) : Set ℂ :=
  (connectednessLocus n ∩ canonicalLens n) \ (capturedSet n ∪ Set.range Complex.ofReal)

def IsComplexPisot (c : ℂ) : Prop :=
  c ∉ Set.range Complex.ofReal ∧ IsIntegral ℤ c ∧ 1 < ‖c‖ ∧
    ∀ w : ℂ, Polynomial.aeval w (minpoly ℤ c) = 0 → w ≠ c → w ≠ starRingEnd ℂ c → ‖w‖ < 1

noncomputable def witnessPoly : Polynomial ℤ :=
  Polynomial.X ^ 6 + 2 * Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2

def IsWitnessRoot (z : ℂ) : Prop :=
  Polynomial.aeval z witnessPoly = 0 ∧ 0 < z.re ∧ 1 < z.im

def invBranchDeriv (q : ℂ) (u : List ℤ) (dz0 : ℂ) (w0 : ℂ) : ℂ :=
  (u.foldl (fun p : ℂ × ℂ => fun e : ℤ => (q * p.1 - (e : ℂ), q * p.2 + p.1)) (w0, dz0)).2

theorem markedPoint_mem_connectednessLocus_iff :
    (∀ n : ℕ, 2 ≤ n → ∀ c : ℂ, 1 < ‖c‖ →
      ((2 * c ∈ collinearAttractor c (2 * n - 1) ↔ (1 : ℂ) ∈ normDiffAttractor c n) ∧
       (2 * c ∈ collinearAttractor c (2 * n - 1) → c ∈ connectednessLocus n))) ∧
    (∀ c : ℂ, 1 < ‖c‖ →
      (c ∈ connectednessLocus 2 ↔ 2 * c ∈ collinearAttractor c 3)) := by
  sorry

theorem canonicalLens_eq_and_capturedSet_open_subset_interior (n : ℕ) (hn : 2 ≤ n) :
    canonicalLens n = {c : ℂ | 1 < ‖c‖ ∧ ‖c‖ ^ 2 + 2 * |c.re| < 2 * (n : ℝ) - 1} ∧
    (∀ c : ℂ, ∀ k : ℕ, IsCapturedAtDepth n c k ↔
      c ∈ canonicalLens n ∧ c.im ≠ 0 ∧ ∃ u : List ℤ, u.length = k ∧
        (∀ d ∈ u, d ∈ diffDigits n) ∧ invBranchWord c u 1 ∈ canonicalTrap n c) ∧
    (∀ c ∈ canonicalLens n, c.im ≠ 0 → canonicalTrap n c ⊆ normDiffAttractor c n) ∧
    IsOpen (capturedSet n) ∧
    capturedSet n ⊆
      interior (connectednessLocus n) ∩ (canonicalLens n \ Set.range Complex.ofReal) := by
  sorry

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
  sorry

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
  sorry

theorem witnessRoot_trap_separation_and_not_captured (q : ℂ) (hq : IsWitnessRoot q) :
    (∀ u : List ℤ, (∀ d ∈ u, d ∈ diffDigits 2) →
      1 / 5 < max (|coordL1 q (invBranchWord q u 1)| - (3 / 2 - |q.re|) / ‖q‖ ^ 2)
        (|coordL2 q (invBranchWord q u 1)| - 3 / 2)) ∧
    q ∉ capturedSet 2 := by
  sorry

theorem witnessRoot_punctured_disk_capture_and_log_depth (q : ℂ) (hq : IsWitnessRoot q) :
    (∀ c : ℂ, 0 < ‖c - q‖ → ‖c - q‖ < (10 : ℝ)⁻¹ ^ 9 →
      c ∈ capturedSet 2 ∧
      |(captureDepth 2 c : ℝ) - Real.log (1 / ‖c - q‖) / Real.log ‖q‖| ≤ 12) ∧
    Metric.ball q ((10 : ℝ)⁻¹ ^ 9) ⊆ connectednessLocus 2 ∧
    Metric.ball q ((10 : ℝ)⁻¹ ^ 9) ∩ uncapturedSet 2 = {q} ∧
    q ∈ uncapturedSet 2 ∩ interior (connectednessLocus 2) := by
  sorry

theorem witnessRoot_height_one_root_separation (q : ℂ) (hq : IsWitnessRoot q)
    (d : ℕ) (P : Polynomial ℤ) (hP0 : P ≠ 0) (hdeg : P.natDegree = d)
    (hH : ∀ j : ℕ, |P.coeff j| ≤ 1) (c : ℂ) (hroot : Polynomial.aeval c P = 0) :
    (1 / 1000 : ℝ) * ‖q‖⁻¹ ^ d ≤ ‖c - q‖ := by
  sorry

theorem witnessRoot_supercritical_zero_area_and_uncountable_addresses
    (q : ℂ) (hq : IsWitnessRoot q) :
    Real.sqrt 2 < ‖q‖ ∧
    MeasureTheory.volume (collinearAttractor q 2) = 0 ∧
    ¬ Set.Countable {t : ℕ → ℤ | (∀ k : ℕ, t k ∈ collinearDigits 3) ∧
      HasSum (fun k : ℕ => (t k : ℂ) * q⁻¹ ^ k) (2 * q)} := by
  sorry

theorem uncapturedSet_two_fourfold_orbit (q : ℂ) (hq : IsWitnessRoot q) :
    let O : Finset ℂ := {q, -q, starRingEnd ℂ q, -starRingEnd ℂ q}
    O.card = 4 ∧
    (O : Set ℂ) ⊆ uncapturedSet 2 ∩ interior (connectednessLocus 2) ∧
    ∀ w ∈ O, ¬ IsComplexPisot w ∧
      Metric.ball w ((10 : ℝ)⁻¹ ^ 9) ∩ uncapturedSet 2 = {w} ∧
      ∀ c : ℂ, 0 < ‖c - w‖ → ‖c - w‖ < (10 : ℝ)⁻¹ ^ 9 →
        c ∈ capturedSet 2 ∧
        |(captureDepth 2 c : ℝ) - Real.log (1 / ‖c - w‖) / Real.log ‖w‖| ≤ 12 := by
  sorry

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
  sorry

end Arxiv261200498

end
