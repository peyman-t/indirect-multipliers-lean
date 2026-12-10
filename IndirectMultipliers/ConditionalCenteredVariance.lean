import IndirectMultipliers.ConditionalProbeStationary
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Conditional centering of a scalar decoder with predictable mean. -/

namespace IndirectMultipliers.ConditionalCenteredVariance

open MeasureTheory

theorem conditional_centered_mean_zero
    {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) (Y a : Ω → ℝ)
    (hYint : Integrable Y μ) (haint : Integrable a μ)
    (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    [SigmaFinite (μ.trim hm)]
    (ha : StronglyMeasurable[m] a)
    (hmean : μ[Y|m] =ᵐ[μ] a) :
    μ[(fun ω => Y ω - a ω)|m] =ᵐ[μ] (0 : Ω → ℝ) := by
  have hsub := condExp_sub hYint haint m
  have haCE := condExp_of_stronglyMeasurable hm ha haint
  exact (hsub.and hmean).mono (fun ω h => by
    change μ[Y - a|m] ω = (0 : ℝ)
    have h₁ := h.1
    have h₂ := h.2
    simp only [Pi.sub_apply, haCE] at h₁
    rw [h₁, h₂]
    simp)

theorem conditional_centered_second
    {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) (Y a s : Ω → ℝ)
    (hYint : Integrable Y μ)
    (hY2int : Integrable (fun ω => Y ω ^ 2) μ)
    (ha2int : Integrable (fun ω => a ω ^ 2) μ)
    (hcrossint : Integrable (fun ω => a ω * Y ω) μ)
    (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    [SigmaFinite (μ.trim hm)]
    (ha : StronglyMeasurable[m] a)
    (hmean : μ[Y|m] =ᵐ[μ] a)
    (hsecond : μ[(fun ω => Y ω ^ 2)|m] =ᵐ[μ] s) :
    μ[(fun ω => (Y ω - a ω)^2)|m] =ᵐ[μ]
      (fun ω => s ω - a ω ^ 2) := by
  let cross : Ω → ℝ := fun ω => a ω * Y ω
  have hcross2 : Integrable (fun ω => 2 * cross ω) μ :=
    hcrossint.const_mul 2
  have hpath : (fun ω => (Y ω - a ω)^2) =
      ((fun ω => Y ω ^ 2) - (fun ω => 2 * cross ω)) +
        (fun ω => a ω ^ 2) := by
    funext ω
    dsimp [cross]
    ring
  rw [hpath]
  have hsum := condExp_add (hY2int.sub hcross2) ha2int m
  have hsub := condExp_sub hY2int hcross2 m
  have hscale := condExp_smul (μ := μ) (2 : ℝ) cross m
  have hfun : (2 : ℝ) • cross = (fun ω => 2 * cross ω) := by
    funext ω
    simp [Pi.smul_apply]
  rw [hfun] at hscale
  have hcross := condExp_mul_of_stronglyMeasurable_left ha
    hcrossint hYint
  have hfunCross : a * Y = cross := rfl
  rw [hfunCross] at hcross
  have ha2strong : StronglyMeasurable[m] (fun ω => a ω ^ 2) := by
    simpa [pow_two] using ha.mul ha
  have ha2CE := condExp_of_stronglyMeasurable hm ha2strong ha2int
  exact (hsum.and (hsub.and (hscale.and
    (hcross.and (hmean.and hsecond))))).mono (fun ω h => by
      have h₁ := h.1
      have h₂ := h.2.1
      have h₃ := h.2.2.1
      have h₄ := h.2.2.2.1
      have h₅ := h.2.2.2.2.1
      have h₆ := h.2.2.2.2.2
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Pi.mul_apply, smul_eq_mul] at h₁ h₂ h₃ h₄
      simp only [ha2CE] at h₁
      calc
        μ[((fun ω => Y ω ^ 2) - (fun ω => 2 * cross ω)) +
          (fun ω => a ω ^ 2)|m] ω =
            μ[(fun ω => Y ω ^ 2)|m] ω -
              μ[(fun ω => 2 * cross ω)|m] ω + a ω ^ 2 := by
                rw [h₁, h₂]
        _ = s ω - a ω ^ 2 := by
          rw [h₆, h₃, h₄, h₅]
          ring)

end IndirectMultipliers.ConditionalCenteredVariance
