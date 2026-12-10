import IndirectMultipliers.StochasticGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Expected projected-regret budget from the oracle second-moment bounds. -/

namespace IndirectMultipliers.OracleBudget

open MeasureTheory ProbabilityTheory
open IndirectMultipliers.ProjectedRegret

noncomputable def regretBudget {Ω : Type*} {T d : ℕ}
    (D η : ℝ) (Fhat : Fin T → Ω → Fin d → ℝ) (ω : Ω) : ℝ :=
  (D ^ 2 + η ^ 2 * ∑ t : Fin T, sqNorm (Fhat t ω)) / (2 * η)

theorem regret_budget_integrable_and_mean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {T d : ℕ}
    (D η G : ℝ) (hη : 0 < η)
    (Fhat : Fin T → Ω → Fin d → ℝ)
    (hint : ∀ t, Integrable (fun ω => sqNorm (Fhat t ω)) μ)
    (hmoment : ∀ t, (∫ ω, sqNorm (Fhat t ω) ∂μ) ≤ G ^ 2) :
    Integrable (regretBudget D η Fhat) μ ∧
      (∫ ω, regretBudget D η Fhat ω ∂μ) ≤
        D ^ 2 / (2 * η) + η * (T : ℝ) * G ^ 2 / 2 := by
  let S : Ω → ℝ := fun ω => ∑ t : Fin T, sqNorm (Fhat t ω)
  have hS : Integrable S μ := integrable_finset_sum _ (fun t _ => hint t)
  have hform : regretBudget D η Fhat =
      fun ω => (1 / (2 * η)) * (D ^ 2 + η ^ 2 * S ω) := by
    funext ω
    simp [regretBudget, S]
    ring
  have hCint : Integrable (regretBudget D η Fhat) μ := by
    rw [hform]
    exact ((integrable_const _).add (hS.const_mul _)).const_mul _
  have hCeq : (∫ ω, regretBudget D η Fhat ω ∂μ) =
      (1 / (2 * η)) *
        (D ^ 2 + η ^ 2 * (∑ t : Fin T, ∫ ω, sqNorm (Fhat t ω) ∂μ)) := by
    rw [hform, integral_const_mul]
    rw [integral_add (integrable_const _) (hS.const_mul _)]
    rw [integral_const, integral_const_mul]
    rw [show (∫ ω, S ω ∂μ) =
      ∑ t : Fin T, ∫ ω, sqNorm (Fhat t ω) ∂μ by
        exact integral_finset_sum Finset.univ (fun t _ => hint t)]
    simp only [measureReal_univ_eq_one, one_smul]
  have hsum :
      (∑ t : Fin T, ∫ ω, sqNorm (Fhat t ω) ∂μ) ≤
        (T : ℝ) * G ^ 2 := by
    calc
      (∑ t : Fin T, ∫ ω, sqNorm (Fhat t ω) ∂μ) ≤
          ∑ _t : Fin T, G ^ 2 := by
        apply Finset.sum_le_sum
        intro t _
        exact hmoment t
      _ = (T : ℝ) * G ^ 2 := by simp [mul_comm]
  have hηpos : 0 ≤ 1 / (2 * η) := by positivity
  have hbound :
      (1 / (2 * η)) *
          (D ^ 2 + η ^ 2 * (∑ t : Fin T, ∫ ω, sqNorm (Fhat t ω) ∂μ)) ≤
        (1 / (2 * η)) * (D ^ 2 + η ^ 2 * ((T : ℝ) * G ^ 2)) := by
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hsum (sq_nonneg η)) (D ^ 2))
      hηpos
  constructor
  · exact hCint
  · rw [hCeq]
    calc
      (1 / (2 * η)) *
          (D ^ 2 + η ^ 2 * (∑ t : Fin T, ∫ ω, sqNorm (Fhat t ω) ∂μ)) ≤
        (1 / (2 * η)) * (D ^ 2 + η ^ 2 * ((T : ℝ) * G ^ 2)) := hbound
      _ = D ^ 2 / (2 * η) + η * (T : ℝ) * G ^ 2 / 2 := by
        field_simp
        ring

end IndirectMultipliers.OracleBudget
