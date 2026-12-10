import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

/-!
Algebraic steps in the manuscript's restricted-dual and feasibility bounds.
The hypotheses named `hgap` and `hsaddle` are the saddle-point inequalities;
this file does not formalize the stochastic convergence theorem.
-/

namespace IndirectMultipliers

open scoped BigOperators

def violationSum {m : ℕ} (g : Fin m → ℝ) : ℝ :=
  ∑ i, max (g i) 0

theorem box_dual_cost_le_penalty {m : ℕ}
    (g v : Fin m → ℝ) (B : ℝ)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ B) :
    (∑ i, v i * g i) ≤ B * violationSum g := by
  unfold violationSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hg : 0 ≤ g i
  · rw [max_eq_left hg]
    exact mul_le_mul_of_nonneg_right (hv i).2 hg
  · have hneg : g i ≤ 0 := le_of_lt (lt_of_not_ge hg)
    rw [max_eq_right hneg]
    have hmul : v i * g i ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hv i).1 hneg
    simpa using hmul

theorem box_dual_cost_attains_penalty {m : ℕ}
    (g : Fin m → ℝ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ v : Fin m → ℝ,
      (∀ i, 0 ≤ v i ∧ v i ≤ B) ∧
      (∑ i, v i * g i) = B * violationSum g := by
  let v : Fin m → ℝ := fun i => if 0 ≤ g i then B else 0
  refine ⟨v, ?_, ?_⟩
  · intro i
    by_cases hg : 0 ≤ g i <;> simp [v, hg, hB]
  · unfold violationSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hg : 0 ≤ g i
    · simp [v, hg, max_eq_left hg]
    · have hneg : g i ≤ 0 := le_of_lt (lt_of_not_ge hg)
      simp [v, hg, max_eq_right hneg]

theorem slater_multiplier_bound
    (sigma umax u0 multiplierNorm : ℝ)
    (hsigma : 0 < sigma)
    (hdual : u0 + sigma * multiplierNorm ≤ umax) :
    multiplierNorm ≤ (umax - u0) / sigma := by
  apply (le_div_iff₀ hsigma).2
  linarith

theorem objective_deficit_from_gap
    (B violation gap deficit : ℝ)
    (hB : 0 ≤ B) (hviolation : 0 ≤ violation)
    (hgap : deficit + B * violation ≤ gap) :
    deficit ≤ gap := by
  nlinarith [mul_nonneg hB hviolation]

theorem feasibility_from_gap
    (B multiplierMax violation gap deficit : ℝ)
    (hcap : multiplierMax < B)
    (hgap : deficit + B * violation ≤ gap)
    (hsaddle : -(multiplierMax * violation) ≤ deficit) :
    violation ≤ gap / (B - multiplierMax) := by
  apply (le_div_iff₀ (sub_pos.mpr hcap)).2
  nlinarith

theorem distance_from_gap
    (mu gap squaredDistance : ℝ)
    (hmu : 0 < mu)
    (hstrong : mu * squaredDistance / 2 ≤ gap) :
    squaredDistance ≤ 2 * gap / mu := by
  apply (le_div_iff₀ hmu).2
  nlinarith

end IndirectMultipliers
