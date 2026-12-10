import IndirectMultipliers.ConvergenceContinuousOn

/-! A measurable stochastic oracle and continuous projected update give a
measurable next iterate. This discharges one implementation-to-filtration
interface condition of the paper's finite-time theorem. -/

namespace IndirectMultipliers.MeasurableProjectedUpdate

open MeasureTheory

theorem measurable_projected_step
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (z Fhat : Ω → Fin d → ℝ)
    (P : (Fin d → ℝ) → Fin d → ℝ)
    (hz : Measurable z) (hFhat : Measurable Fhat)
    (hP : Continuous P) (η : ℝ) :
    Measurable (fun ω => P (fun i => z ω i - η * Fhat ω i)) := by
  have hinput : Measurable (fun ω => z ω - η • Fhat ω) :=
    hz.sub (hFhat.const_smul η)
  convert hP.measurable.comp hinput using 1

end IndirectMultipliers.MeasurableProjectedUpdate
