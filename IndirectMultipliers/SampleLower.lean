import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! Turning a fixed-confidence estimator into a binary two-point test. -/

namespace IndirectMultipliers.SampleLower

open MeasureTheory

theorem estimator_yields_test {Ω : Type*} [MeasurableSpace Ω]
    (μ₀ μ₁ : Measure Ω) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (est : Ω → ℝ) (q δ ε : ℝ) (hsep : 2 * ε < δ)
    (hgood₀ : MeasurableSet {ω | |est ω - q| ≤ ε})
    (hgood₁ : MeasurableSet {ω | |est ω - (q + δ)| ≤ ε})
    (hsucc₀ : (μ₀.real {ω | |est ω - q| ≤ ε}) ≥ 3 / 4)
    (hsucc₁ : (μ₁.real {ω | |est ω - (q + δ)| ≤ ε}) ≥ 3 / 4) :
    (μ₀.real {ω | q + δ / 2 ≤ est ω}) ≤ 1 / 4 ∧
      (μ₁.real {ω | est ω < q + δ / 2}) ≤ 1 / 4 := by
  have hbad₀ : {ω | q + δ / 2 ≤ est ω} ⊆
      {ω | |est ω - q| ≤ ε}ᶜ := by
    intro ω hbad hgood
    simp only [Set.mem_setOf_eq] at hbad hgood
    have hupper := (abs_le.mp hgood).2
    linarith
  have hbad₁ : {ω | est ω < q + δ / 2} ⊆
      {ω | |est ω - (q + δ)| ≤ ε}ᶜ := by
    intro ω hbad hgood
    simp only [Set.mem_setOf_eq] at hbad hgood
    have hlower := (abs_le.mp hgood).1
    linarith
  have hmeasure₀ := measureReal_mono (μ := μ₀) hbad₀
  have hmeasure₁ := measureReal_mono (μ := μ₁) hbad₁
  rw [measureReal_compl hgood₀, measureReal_univ_eq_one] at hmeasure₀
  rw [measureReal_compl hgood₁, measureReal_univ_eq_one] at hmeasure₁
  constructor <;> linarith

end IndirectMultipliers.SampleLower
