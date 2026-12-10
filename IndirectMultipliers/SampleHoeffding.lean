import IndirectMultipliers.BernoulliSample
import IndirectMultipliers.BernoulliHoeffding
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The exponential fixed-confidence bound for the clipped-log estimator. -/

namespace IndirectMultipliers.SampleHoeffding

open MeasureTheory ProbabilityTheory
open scoped NNReal
open IndirectMultipliers.ClippedLog
open IndirectMultipliers.BernoulliSample
open IndirectMultipliers.BernoulliHoeffding

private theorem subgaussian_neg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → ℝ) (c : ℝ≥0)
    (hY : HasSubgaussianMGF Y c μ) :
    HasSubgaussianMGF (fun ω => -Y ω) c μ := by
  constructor
  · intro t
    convert hY.integrable_exp_mul (-t) using 1
    ext ω
    ring
  · intro t
    convert hY.mgf_le (-t) using 1
    · simp [mgf, mul_neg, neg_mul]
    · ring

/-- Two-sided Hoeffding bound for an average, given the sharp centered MGF
certificate for each independent summand. -/
theorem empiricalMean_two_sided_of_subgaussian
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (hindep : iIndepFun X μ)
    (p c : ℝ) (hc : 0 ≤ c)
    (hsubG : ∀ i, HasSubgaussianMGF (fun ω => X i ω - p) (1 / 4) μ) :
    μ.real {ω | c ≤ |empiricalMean n X ω - p|} ≤
      2 * Real.exp (-2 * (n : ℝ) * c ^ 2) := by
  let V := empiricalMean n X
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcenter (ω : Ω) :
      (n : ℝ) * (V ω - p) = ∑ i : Fin n, (X i ω - p) := by
    simp [V, empiricalMean, Finset.sum_sub_distrib]
    field_simp
  have hY : iIndepFun (fun i ω => X i ω - p) μ := by
    simpa [Function.comp_def] using
      (hindep.comp (fun _ (x : ℝ) => x - p) (by intro i; fun_prop))
  have hZ : iIndepFun (fun i ω => p - X i ω) μ := by
    simpa [Function.comp_def] using
      (hindep.comp (fun _ (x : ℝ) => p - x) (by intro i; fun_prop))
  have htailU := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (s := Finset.univ) (X := fun i ω => X i ω - p)
    (c := fun _ => (1 / 4 : ℝ≥0)) (ε := (n : ℝ) * c) hY
    (by intro i _; exact hsubG i) (mul_nonneg hnR.le hc)
  have htailL := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (s := Finset.univ) (X := fun i ω => p - X i ω)
    (c := fun _ => (1 / 4 : ℝ≥0)) (ε := (n : ℝ) * c) hZ
    (by
      intro i _
      convert subgaussian_neg μ (fun ω => X i ω - p) (1 / 4) (hsubG i) using 1
      ext ω
      ring)
    (mul_nonneg hnR.le hc)
  have hExp :
      -((n : ℝ) * c) ^ 2 /
          (2 * (↑(∑ _i : Fin n, (1 / 4 : ℝ≥0)) : ℝ)) =
        -2 * (n : ℝ) * c ^ 2 := by
    have hsumc :
        (↑(∑ _i : Fin n, (1 / 4 : ℝ≥0)) : ℝ) = (n : ℝ) / 4 := by
      norm_num [Finset.sum_const]
      ring
    rw [hsumc]
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
    field_simp
    ring
  have hupper :
      μ.real {ω | c ≤ V ω - p} ≤ Real.exp (-2 * (n : ℝ) * c ^ 2) := by
    have hset : {ω | c ≤ V ω - p} =
        {ω | (n : ℝ) * c ≤ ∑ i : Fin n, (X i ω - p)} := by
      ext ω
      simp only [Set.mem_setOf_eq]
      rw [← hcenter ω]
      exact (mul_le_mul_left hnR).symm
    rw [hset]
    simpa only [hExp] using htailU
  have hlower :
      μ.real {ω | c ≤ p - V ω} ≤ Real.exp (-2 * (n : ℝ) * c ^ 2) := by
    have hcenterneg (ω : Ω) :
        (n : ℝ) * (p - V ω) = ∑ i : Fin n, (p - X i ω) := by
      simp [V, empiricalMean, Finset.sum_sub_distrib]
      field_simp
      ring
    have hset : {ω | c ≤ p - V ω} =
        {ω | (n : ℝ) * c ≤ ∑ i : Fin n, (p - X i ω)} := by
      ext ω
      simp only [Set.mem_setOf_eq]
      rw [← hcenterneg ω]
      exact (mul_le_mul_left hnR).symm
    rw [hset]
    simpa only [hExp] using htailL
  have hbad : {ω | c ≤ |V ω - p|} ⊆
      {ω | c ≤ V ω - p} ∪ {ω | c ≤ p - V ω} := by
    intro ω hω
    rcases le_total 0 (V ω - p) with hnonneg | hnonpos
    · left
      simpa [abs_of_nonneg hnonneg] using hω
    · right
      have habs : |V ω - p| = -(V ω - p) := abs_of_nonpos hnonpos
      change c ≤ |V ω - p| at hω
      rw [habs] at hω
      change c ≤ p - V ω
      linarith
  have hUnion := measureReal_union_le
    (μ := μ) {ω | c ≤ V ω - p} {ω | c ≤ p - V ω}
  have hmono := measureReal_mono (μ := μ) hbad
  change μ.real {ω | c ≤ |V ω - p|} ≤
    2 * Real.exp (-2 * (n : ℝ) * c ^ 2)
  calc
    _ ≤ μ.real {ω | c ≤ V ω - p} +
        μ.real {ω | c ≤ p - V ω} := hmono.trans hUnion
    _ ≤ Real.exp (-2 * (n : ℝ) * c ^ 2) +
        Real.exp (-2 * (n : ℝ) * c ^ 2) := add_le_add hupper hlower
    _ = _ := by ring

/-- Sharp exponential confidence transfer for the paper's clipped estimator,
given a sub-Gaussian MGF certificate for each independent sample. -/
theorem clipped_log_hoeffding_of_subgaussian
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (hindep : iIndepFun X μ)
    (Q q ε : ℝ) (hQ : 0 < Q) (hq₀ : 0 ≤ q) (hqQ : q ≤ Q)
    (hε : 0 < ε)
    (hsubG : ∀ i, HasSubgaussianMGF
      (fun ω => X i ω - Real.exp (-q / Q)) (1 / 4) μ) :
    μ.real {ω | ε <
      |-Q * Real.log (clip (Real.exp (-1)) (empiricalMean n X ω)) - q|} ≤
      2 * Real.exp (-2 * (n : ℝ) * ε ^ 2 /
        ((Real.exp 1) ^ 2 * Q ^ 2)) := by
  let V := empiricalMean n X
  let c := ε / (Q * Real.exp 1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hsubset :
      {ω | ε < |-Q * Real.log (clip (Real.exp (-1)) (V ω)) - q|} ⊆
        {ω | c ≤ |V ω - Real.exp (-q / Q)|} := by
    intro ω hω
    have hprice := clipped_price_error Q q (V ω) hQ hq₀ hqQ
    have hprod : ε < Q * Real.exp 1 * |V ω - Real.exp (-q / Q)| :=
      lt_of_lt_of_le hω hprice
    have hcoef : 0 < Q * Real.exp 1 := mul_pos hQ (Real.exp_pos _)
    exact le_of_lt ((div_lt_iff₀ hcoef).mpr (by nlinarith [hprod]))
  have htail := empiricalMean_two_sided_of_subgaussian
    μ n hn X hindep (Real.exp (-q / Q)) c hc hsubG
  have hE : -2 * (n : ℝ) * c ^ 2 =
      -2 * (n : ℝ) * ε ^ 2 / ((Real.exp 1) ^ 2 * Q ^ 2) := by
    dsimp [c]
    rw [div_pow, mul_pow]
    rw [mul_comm (Q ^ 2) ((Real.exp 1) ^ 2)]
    ring
  change μ.real {ω | ε <
    |-Q * Real.log (clip (Real.exp (-1)) (V ω)) - q|} ≤ _
  calc
    _ ≤ μ.real {ω | c ≤ |V ω - Real.exp (-q / Q)|} :=
      measureReal_mono hsubset
    _ ≤ 2 * Real.exp (-2 * (n : ℝ) * c ^ 2) := htail
    _ = _ := by rw [hE]

/-- The paper's sharp fixed-scale Hoeffding display for independent binary
zero marks. The mean assumption states the fixed-scale law at `β = 1/Q`. -/
theorem independent_binary_clipped_log_hoeffding
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (hindep : iIndepFun X μ)
    (hX : ∀ i, Integrable (X i) μ)
    (hbinary : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (Q q ε : ℝ) (hQ : 0 < Q) (hq₀ : 0 ≤ q) (hqQ : q ≤ Q)
    (hε : 0 < ε)
    (hmean : ∀ i, μ[X i] = Real.exp (-q / Q)) :
    μ.real {ω | ε <
      |-Q * Real.log (clip (Real.exp (-1)) (empiricalMean n X ω)) - q|} ≤
      2 * Real.exp (-2 * (n : ℝ) * ε ^ 2 /
        ((Real.exp 1) ^ 2 * Q ^ 2)) := by
  have hp0 : 0 ≤ Real.exp (-q / Q) := (Real.exp_pos _).le
  have hp1 : Real.exp (-q / Q) ≤ 1 := by
    have hqdiv : 0 ≤ q / Q := div_nonneg hq₀ hQ.le
    have hneg : -q / Q ≤ 0 := by simpa only [neg_div] using neg_nonpos.mpr hqdiv
    have h := Real.exp_le_exp.mpr hneg
    simpa using h
  apply clipped_log_hoeffding_of_subgaussian μ n hn X hindep
    Q q ε hQ hq₀ hqQ hε
  intro i
  exact binary_subgaussian μ (X i) (hX i) (hbinary i)
    (Real.exp (-q / Q)) hp0 hp1 (hmean i)

/-- The paper's displayed sample budget gives confidence at least `3/4`. -/
theorem independent_binary_clipped_log_fixed_confidence
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (hindep : iIndepFun X μ)
    (hX : ∀ i, Integrable (X i) μ)
    (hbinary : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (Q q ε : ℝ) (hQ : 0 < Q) (hq₀ : 0 ≤ q) (hqQ : q ≤ Q)
    (hε : 0 < ε)
    (hmean : ∀ i, μ[X i] = Real.exp (-q / Q))
    (hbudget : (Real.exp 1) ^ 2 * Q ^ 2 * Real.log 8 / (2 * ε ^ 2) ≤
      (n : ℝ)) :
    μ.real {ω | ε <
      |-Q * Real.log (clip (Real.exp (-1)) (empiricalMean n X ω)) - q|} ≤
      1 / 4 := by
  have htail := independent_binary_clipped_log_hoeffding
    μ n hn X hindep hX hbinary Q q ε hQ hq₀ hqQ hε hmean
  have ha : 0 < (Real.exp 1) ^ 2 * Q ^ 2 := by positivity
  have hb : 0 < 2 * ε ^ 2 := by positivity
  have hbudget' :
      (Real.exp 1) ^ 2 * Q ^ 2 * Real.log 8 ≤
        2 * (n : ℝ) * ε ^ 2 := by
    have h := (div_le_iff₀ hb).mp hbudget
    nlinarith
  have harg :
      -2 * (n : ℝ) * ε ^ 2 / ((Real.exp 1) ^ 2 * Q ^ 2) ≤
        -Real.log 8 := by
    apply (div_le_iff₀ ha).2
    nlinarith [hbudget']
  have hexp :
      Real.exp (-2 * (n : ℝ) * ε ^ 2 /
          ((Real.exp 1) ^ 2 * Q ^ 2)) ≤ 1 / 8 := by
    calc
      _ ≤ Real.exp (-Real.log 8) := Real.exp_le_exp.mpr harg
      _ = 1 / 8 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  exact htail.trans (by nlinarith)

end IndirectMultipliers.SampleHoeffding
