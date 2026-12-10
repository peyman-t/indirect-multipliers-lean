import Mathlib.Probability.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import IndirectMultipliers.SampleUpper

/-!
The variance bound for an empirical zero frequency of independent fixed-scale
binary probes. Pairwise independence is enough for this second-moment claim.
-/

namespace IndirectMultipliers.BernoulliSample

open MeasureTheory ProbabilityTheory
open IndirectMultipliers.ClippedLog

noncomputable def empiricalMean {Ω : Type*} (n : ℕ)
    (X : Fin n → Ω → ℝ) : Ω → ℝ :=
  fun ω => (1 / (n : ℝ)) * ∑ i : Fin n, X i ω

theorem empiricalMean_variance_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (X : Fin n → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hbound : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1)
    (hindep : ∀ i j, i ≠ j → IndepFun (X i) (X j) μ) :
    variance (empiricalMean n X) μ ≤ 1 / (4 * (n : ℝ)) := by
  let S : Ω → ℝ := ∑ i : Fin n, X i
  have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin n)))
      (fun i j => IndepFun (X i) (X j) μ) := by
    intro i _ j _ hij
    exact hindep i j hij
  have hvarsum : variance S μ = ∑ i : Fin n, variance (X i) μ := by
    simpa [S] using
      (IndepFun.variance_sum (s := (Finset.univ : Finset (Fin n)))
        (X := X) (by intro i _; exact hX i) hpair)
  have hvarone (i : Fin n) : variance (X i) μ ≤ (1 : ℝ) / 4 := by
    have hae : ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
      Filter.Eventually.of_forall (fun ω => hbound i ω)
    have h := variance_le_sq_of_bounded hae (hX i).1.aemeasurable
    norm_num at h ⊢
    exact h
  have hsum : (∑ i : Fin n, variance (X i) μ) ≤ (n : ℝ) / 4 := by
    calc
      (∑ i : Fin n, variance (X i) μ) ≤
          ∑ _i : Fin n, (1 : ℝ) / 4 := by
        apply Finset.sum_le_sum
        intro i _
        exact hvarone i
      _ = (n : ℝ) / 4 := by simp [div_eq_mul_inv]
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hfun : empiricalMean n X = fun ω => (1 / (n : ℝ)) * S ω := by
    funext ω
    simp [empiricalMean, S, Finset.sum_apply]
  calc
    variance (empiricalMean n X) μ = (1 / (n : ℝ))^2 * variance S μ := by
      rw [hfun]
      exact variance_mul (1 / (n : ℝ)) S μ
    _ = (1 / (n : ℝ))^2 * (∑ i : Fin n, variance (X i) μ) := by rw [hvarsum]
    _ ≤ (1 / (n : ℝ))^2 * ((n : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = 1 / (4 * (n : ℝ)) := by field_simp; ring

/-- A fixed zero probability is preserved by the empirical average. -/
theorem empiricalMean_mean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (s : ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∀ i, μ[X i] = s) :
    μ[empiricalMean n X] = s := by
  let S : Ω → ℝ := ∑ i : Fin n, X i
  have hfun : empiricalMean n X = fun ω => (1 / (n : ℝ)) * S ω := by
    funext ω
    simp [empiricalMean, S, Finset.sum_apply]
  rw [hfun, integral_const_mul]
  have hS : μ[S] = ∑ i : Fin n, μ[X i] := by
    simpa [S] using
      (integral_finset_sum Finset.univ
        (fun i _ => (hX i).integrable one_le_two))
  rw [hS]
  simp only [hmean, Finset.sum_const_zero, Finset.card_fin]
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  field_simp

/-- Independent bounded zero indicators, at the fixed scale `β=1/Q`, satisfy
the clipped-log confidence bound once `n (ε/(Qe))² ≥ 1`. -/
theorem independent_clipped_log_confidence
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (X : Fin n → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hbound : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1)
    (hindep : ∀ i j, i ≠ j → IndepFun (X i) (X j) μ)
    (Q q ε : ℝ) (hQ : 0 < Q) (hq₀ : 0 ≤ q) (hqQ : q ≤ Q)
    (hε : 0 < ε)
    (hmean : ∀ i, μ[X i] = Real.exp (-q / Q))
    (hbudget : 1 ≤ (n : ℝ) * (ε / (Q * Real.exp 1))^2) :
    μ.real {ω | ε <
      |-Q * Real.log (clip (Real.exp (-1)) (empiricalMean n X ω)) - q|} ≤
        1 / 4 := by
  let V := empiricalMean n X
  let S : Ω → ℝ := ∑ i : Fin n, X i
  have hfun : V = fun ω => (1 / (n : ℝ)) * S ω := by
    funext ω
    simp [V, empiricalMean, S, Finset.sum_apply]
  have hS : MemLp S 2 μ := by
    exact memLp_finset_sum' Finset.univ (fun i _ => hX i)
  have hV : MemLp V 2 μ := by
    rw [hfun]
    exact hS.const_mul (1 / (n : ℝ))
  have hVmean : μ[V] = Real.exp (-q / Q) :=
    empiricalMean_mean μ n hn X _ hX hmean
  have hVvar := empiricalMean_variance_le μ n hn X hX hbound hindep
  let c : ℝ := ε / (Q * Real.exp 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hnreal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : 0 < 4 * (n : ℝ) := by positivity
  have hvCross : variance V μ * (4 * (n : ℝ)) ≤ 1 :=
    (le_div_iff₀ hden).mp hVvar
  have hprod : (4 * variance V μ - c^2) * (n : ℝ) ≤ 0 := by
    change 1 ≤ (n : ℝ) * c^2 at hbudget
    nlinarith [hvCross, hbudget]
  have hvar4 : 4 * variance V μ ≤ c^2 := by
    by_contra hnot
    have hpos : 0 < 4 * variance V μ - c^2 :=
      sub_pos.mpr (lt_of_not_ge hnot)
    have hprodpos := mul_pos hpos hnreal
    exact (not_le_of_gt hprodpos) hprod
  have hratio : variance V μ / c^2 ≤ 1 / 4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hc)).2
    nlinarith [hvar4]
  have h := SampleUpper.clipped_log_confidence_from_variance μ V hV
    Q q ε hQ hq₀ hqQ hε hVmean hratio
  simpa [V, c] using h

end IndirectMultipliers.BernoulliSample
