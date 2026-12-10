import Mathlib.Probability.Variance
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Exact expectation and variance of independent stochastic rounding. -/

namespace IndirectMultipliers.StochasticRounding

open MeasureTheory ProbabilityTheory

private theorem variance_const_add
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : MemLp X 2 μ)
    (a : ℝ) :
    variance (fun ω => a + X ω) μ = variance X μ := by
  have hY : MemLp (fun ω => a + X ω) 2 μ :=
    (memLp_const a).add hX
  have hmean : (∫ ω, a + X ω ∂μ) = a + (∫ ω, X ω ∂μ) := by
    rw [integral_add (integrable_const _) (hX.integrable one_le_two)]
    simp
  rw [variance_eq_integral hY.1.aemeasurable,
      variance_eq_integral hX.1.aemeasurable, hmean]
  congr 1
  funext ω
  ring

/-- For independent bounded random offsets, any deterministic integer (or
real) base levels give an unbiased sum when each offset has the specified
fractional mean. -/
theorem rounded_sum_mean_variance
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M : ℕ}
    (d : ℝ) (k p w : Fin M → ℝ) (B : Fin M → Ω → ℝ)
    (hrelation : ∀ r, w r = d * (k r + p r))
    (hB : ∀ r, MemLp (B r) 2 μ)
    (hbound : ∀ r ω, 0 ≤ B r ω ∧ B r ω ≤ 1)
    (hmean : ∀ r, μ[B r] = p r)
    (hindep : ∀ r s, r ≠ s → IndepFun (B r) (B s) μ) :
    (∫ ω, d * (∑ r : Fin M, (k r + B r ω)) ∂μ) =
        ∑ r : Fin M, w r ∧
      variance (fun ω => d * (∑ r : Fin M, (k r + B r ω))) μ ≤
        (M : ℝ) * d ^ 2 / 4 := by
  let S : Ω → ℝ := ∑ r : Fin M, B r
  let C : ℝ := ∑ r : Fin M, k r
  have hS : MemLp S 2 μ :=
    memLp_finset_sum' Finset.univ (fun r _ => hB r)
  have hpoint :
      (fun ω => d * (∑ r : Fin M, (k r + B r ω))) =
        (fun ω => d * (C + S ω)) := by
    funext ω
    simp [S, C, Finset.sum_add_distrib, Finset.sum_apply]
  constructor
  · rw [hpoint, integral_const_mul]
    have hmeanS : μ[S] = ∑ r : Fin M, p r := by
      have h := integral_finset_sum Finset.univ
        (fun r _ => (hB r).integrable one_le_two)
      simpa [S, Finset.sum_apply, hmean] using h
    have hmeanC : (∫ ω, C + S ω ∂μ) = C + μ[S] := by
      rw [integral_add (integrable_const _) (hS.integrable one_le_two)]
      simp
    rw [hmeanC, hmeanS]
    change d * ((∑ r : Fin M, k r) + ∑ r : Fin M, p r) = ∑ r : Fin M, w r
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun r _ => (hrelation r).symm)
  · rw [hpoint]
    have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin M)))
        (fun r s => IndepFun (B r) (B s) μ) := by
      intro r _ s _ hrs
      exact hindep r s hrs
    have hvarsum : variance S μ = ∑ r : Fin M, variance (B r) μ := by
      simpa [S] using
        (IndepFun.variance_sum (s := (Finset.univ : Finset (Fin M)))
          (X := B) (by intro r _; exact hB r) hpair)
    have hvarone (r : Fin M) : variance (B r) μ ≤ (1 : ℝ) / 4 := by
      have hae : ∀ᵐ ω ∂μ, B r ω ∈ Set.Icc (0 : ℝ) 1 :=
        Filter.Eventually.of_forall (fun ω => hbound r ω)
      have h := variance_le_sq_of_bounded hae (hB r).1.aemeasurable
      norm_num at h ⊢
      exact h
    have hsum : (∑ r : Fin M, variance (B r) μ) ≤ (M : ℝ) / 4 := by
      calc
        (∑ r : Fin M, variance (B r) μ) ≤ ∑ _r : Fin M, (1 : ℝ) / 4 := by
          apply Finset.sum_le_sum
          intro r _
          exact hvarone r
        _ = (M : ℝ) / 4 := by simp [div_eq_mul_inv]
    have hvar : variance (fun ω => C + S ω) μ = variance S μ :=
      variance_const_add μ S hS C
    calc
      variance (fun ω => d * (C + S ω)) μ =
          d ^ 2 * variance (fun ω => C + S ω) μ := variance_mul d _ μ
      _ = d ^ 2 * variance S μ := by rw [hvar]
      _ = d ^ 2 * (∑ r : Fin M, variance (B r) μ) := by rw [hvarsum]
      _ ≤ d ^ 2 * ((M : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = (M : ℝ) * d ^ 2 / 4 := by ring

noncomputable def roundFraction (d w : ℝ) : ℝ :=
  w / d - (⌊w / d⌋₊ : ℝ)

theorem roundFraction_mem_Ico (d w : ℝ) (hd : 0 < d) (hw : 0 ≤ w) :
    roundFraction d w ∈ Set.Ico (0 : ℝ) 1 := by
  have hratio : 0 ≤ w / d := div_nonneg hw hd.le
  constructor
  · exact sub_nonneg.mpr (Nat.floor_le hratio)
  · have h := Nat.lt_floor_add_one (w / d)
    dsimp [roundFraction]
    linarith

/-- Equation (rounding): independent stochastic rounding of bounded local
prices is exactly unbiased, with aggregate variance at most `M d²/4`. -/
theorem stochastic_rounding_mean_variance
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M : ℕ}
    (d : ℝ) (hd : 0 < d) (w : Fin M → ℝ)
    (B : Fin M → Ω → ℝ)
    (hB : ∀ r, MemLp (B r) 2 μ)
    (hbound : ∀ r ω, 0 ≤ B r ω ∧ B r ω ≤ 1)
    (hmean : ∀ r, μ[B r] = roundFraction d (w r))
    (hindep : ∀ r s, r ≠ s → IndepFun (B r) (B s) μ) :
    (∫ ω, d * (∑ r : Fin M,
        ((⌊w r / d⌋₊ : ℝ) + B r ω)) ∂μ) =
        ∑ r : Fin M, w r ∧
      variance (fun ω => d * (∑ r : Fin M,
        ((⌊w r / d⌋₊ : ℝ) + B r ω))) μ ≤
        (M : ℝ) * d ^ 2 / 4 := by
  have hrelation (r : Fin M) :
      w r = d * ((⌊w r / d⌋₊ : ℝ) + roundFraction d (w r)) := by
    dsimp [roundFraction]
    field_simp
    ring
  exact rounded_sum_mean_variance μ d
    (fun r => (⌊w r / d⌋₊ : ℝ)) (fun r => roundFraction d (w r)) w B
    hrelation hB hbound hmean hindep

end IndirectMultipliers.StochasticRounding
