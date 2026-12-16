import IndirectMultipliers.StochasticRounding

/-! Rounding with a saturating field. Fix the state before the update, so
the expectation and variance below refer only to the current random draws. -/

namespace IndirectMultipliers.StochasticRounding

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma shifted_second {X : Ω → ℝ} (hX : MemLp X 2 μ) (c : ℝ) :
    (∫ ω, (X ω - c)^2 ∂μ) = variance X μ + (μ[X] - c)^2 := by
  rw [variance_def' hX]
  simp only [sub_sq', Pi.pow_apply]
  rw [integral_sub, integral_add]; rotate_left
  · exact hX.integrable_sq
  · exact integrable_const _
  · exact hX.integrable_sq.add (integrable_const _)
  · exact ((hX.integrable one_le_two).const_mul 2).mul_const' _
  simp only [integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul,
    integral_mul_const, integral_const_mul]
  ring

/-- Uniform variance contraction and an excess-loss bound for any unbiased
scalar draw. The variable R is the largest represented value, L times the spacing. -/
theorem saturated_moments {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (q v R : ℝ) (hm : μ[X] = q) (hv : variance X μ ≤ v) :
    let Y := fun ω => min (X ω) R
    q - μ[Y] = (∫ ω, max (X ω - R) 0 ∂μ) ∧
    q - μ[Y] ≤ (q - R + Real.sqrt ((q - R)^2 + v)) / 2 ∧
    variance Y μ ≤ variance X μ := by
  let Y := fun ω => min (X ω) R
  let A := fun ω => |X ω - R|
  have hA : MemLp A 2 μ := (hX.sub (memLp_const R)).abs
  have hid : Y = (fun ω => (1/2 : ℝ) * ((X ω + R) - A ω)) := by
    funext ω
    dsimp [Y, A]
    rcases le_total (X ω) R with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hY : MemLp Y 2 μ := by
    rw [hid]
    exact ((hX.add (memLp_const R)).sub hA).const_mul _
  refine ⟨?_, ?_, ?_⟩
  · have heq : (fun ω => max (X ω - R) 0) = (fun ω => X ω - Y ω) := by
      funext ω
      dsimp [Y]
      rcases le_total (X ω) R with h|h
      · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, sub_self]
      · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]
    rw [heq, integral_sub (hX.integrable one_le_two) (hY.integrable one_le_two), hm]
  · have hAbs : μ[A] ≤ Real.sqrt ((q-R)^2+v) := by
      apply Real.le_sqrt_of_sq_le
      have h := variance_nonneg A μ
      rw [variance_def' hA] at h
      have h2 : μ[A ^ 2] = variance X μ + (q - R)^2 := by
        simp only [A, Pi.pow_apply, sq_abs, shifted_second hX, hm]
      linarith
    have hmean : μ[Y] = (1/2 : ℝ) * (q + R - μ[A]) := by
      have hXR : Integrable (fun ω => X ω + R) μ :=
        (hX.integrable one_le_two).add (integrable_const R)
      rw [hid, integral_const_mul, integral_sub hXR (hA.integrable one_le_two),
          integral_add (hX.integrable one_le_two) (integrable_const R), hm]
      simp
    change q - μ[Y] ≤ _
    linarith
  · have hpoint : ∀ ω, (Y ω - min q R)^2 ≤ (X ω - q)^2 := by
      intro ω
      have he : |Y ω - min q R| ≤ |X ω - q| := by
        simpa [Y] using abs_min_sub_min_le_max (X ω) R q R
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
    have h : (∫ ω, (Y ω - min q R)^2 ∂μ) ≤ ∫ ω, (X ω - q)^2 ∂μ :=
      integral_mono (hY.sub (memLp_const _)).integrable_sq
        (hX.sub (memLp_const _)).integrable_sq hpoint
    rw [shifted_second hY, shifted_second hX, hm, sub_self, zero_pow (by decide), add_zero] at h
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans h

/-- Specialization to independent stochastic rounding on local grids. -/
theorem saturated_rounding (μ : Measure Ω) [IsProbabilityMeasure μ] {M : ℕ}
    (d : ℝ) (hd : 0 < d) (w : Fin M → ℝ) (R : ℝ)
    (B : Fin M → Ω → ℝ)
    (hB : ∀ r, MemLp (B r) 2 μ)
    (hbound : ∀ r ω, 0 ≤ B r ω ∧ B r ω ≤ 1)
    (hmean : ∀ r, μ[B r] = roundFraction d (w r))
    (hindep : ∀ r s, r ≠ s → IndepFun (B r) (B s) μ) :
    let X := fun ω => d * (∑ r : Fin M, ((⌊w r / d⌋₊ : ℝ) + B r ω))
    let q := ∑ r, w r
    let Y := fun ω => min (X ω) R
    q - μ[Y] = (∫ ω, max (X ω - R) 0 ∂μ) ∧
    q - μ[Y] ≤ (q - R + Real.sqrt ((q - R)^2 + M * d^2/4)) / 2 ∧
    variance Y μ ≤ M * d^2/4 := by
  let X := fun ω => d * (∑ r : Fin M, ((⌊w r / d⌋₊ : ℝ) + B r ω))
  have hX : MemLp X 2 μ :=
    (memLp_finset_sum Finset.univ
      (f := fun r ω => (⌊w r / d⌋₊ : ℝ) + B r ω)
      (fun r _ => (memLp_const _).add (hB r))).const_mul d
  obtain ⟨he, hv⟩ := stochastic_rounding_mean_variance μ d hd w B hB hbound hmean hindep
  obtain ⟨heq, hup, hvar⟩ := saturated_moments hX _ _ R he hv
  exact ⟨heq, hup, hvar.trans hv⟩

/-- Replacing q by Q gives the uniform scalar bias budget in Table C.1. -/
theorem saturation_envelope_mono {q Q v R : ℝ} (hq : q ≤ Q) (hv : 0 ≤ v) :
    (q - R + Real.sqrt ((q - R)^2 + v)) / 2 ≤
    (Q - R + Real.sqrt ((Q - R)^2 + v)) / 2 := by
  let w := Q - R
  let u := q - R
  have huw : u ≤ w := sub_le_sub_right hq R
  have hsq : (-w)^2 ≤ w^2 + v := by rw [neg_sq]; exact le_add_of_nonneg_right hv
  have hpos := Real.le_sqrt_of_sq_le hsq
  have hp : 0 ≤ w + Real.sqrt (w^2 + v) := by linarith
  have hup : Real.sqrt (u^2 + v) ≤ w - u + Real.sqrt (w^2 + v) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg (sub_nonneg.mpr huw) (Real.sqrt_nonneg _), ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr huw) hp, Real.sq_sqrt (add_nonneg (sq_nonneg w) hv)]
  change (u + Real.sqrt (u^2 + v)) / 2 ≤ (w + Real.sqrt (w^2 + v)) / 2
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    u + Real.sqrt (u^2 + v) ≤ u + (w - u + Real.sqrt (w^2 + v)) :=
      add_le_add_left hup _
    _ = w + Real.sqrt (w^2 + v) := by ring

end IndirectMultipliers.StochasticRounding
