import IndirectMultipliers.Optimization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import IndirectMultipliers.LogBestResponse

/-! Exact rational checks for the paper's three-agent, four-resource debugging
instance. The logarithmic utility maximum follows from `LogBestResponse`.
-/

namespace IndirectMultipliers.SmallInstance

open scoped BigOperators

noncomputable def A (r : Fin 4) (s : Fin 3) : ℝ :=
  match r.val, s.val with
  | 0, 0 => 1
  | 0, 1 => 4 / 5
  | 0, 2 => 1 / 5
  | 1, 0 => 3 / 10
  | 1, 1 => 1
  | 1, 2 => 4 / 5
  | 2, 0 => 7 / 10
  | 2, 1 => 1 / 10
  | 2, 2 => 1
  | 3, 0 => 1 / 2
  | 3, 1 => 3 / 5
  | 3, 2 => 7 / 10
  | _, _ => 0

noncomputable def capacity (r : Fin 4) : ℝ :=
  match r.val with
  | 0 => 12 / 5
  | 1 => 11 / 5
  | 2 => 2
  | 3 => 19 / 10
  | _ => 0

noncomputable def weight (s : Fin 3) : ℝ :=
  match s.val with
  | 0 => 2
  | 1 => 3 / 2
  | 2 => 5 / 2
  | _ => 0

noncomputable def residual (x : Fin 3 → ℝ) (r : Fin 4) : ℝ :=
  (∑ s : Fin 3, A r s * x s) - capacity r

theorem A_nonneg (r : Fin 4) (s : Fin 3) : 0 ≤ A r s := by
  fin_cases r <;> fin_cases s <;> norm_num [A]

theorem capacity_ge_sigma (r : Fin 4) : (19 / 10 : ℝ) ≤ capacity r := by
  fin_cases r <;> norm_num [capacity]

theorem weight_pos (s : Fin 3) : 0 < weight s := by
  fin_cases s <;> norm_num [weight]

theorem zero_strictly_feasible (r : Fin 4) :
    residual (fun _ => 0) r ≤ -(19 / 10 : ℝ) := by
  simp [residual]
  exact capacity_ge_sigma r

theorem column_sum_zero : (∑ r : Fin 4, A r 0) = (5 / 2 : ℝ) := by
  norm_num [Fin.sum_univ_succ, A]

theorem column_sum_one : (∑ r : Fin 4, A r 1) = (5 / 2 : ℝ) := by
  norm_num [Fin.sum_univ_succ, A]

theorem column_sum_two : (∑ r : Fin 4, A r 2) = (27 / 10 : ℝ) := by
  norm_num [Fin.sum_univ_succ, A]

theorem common_column_bound (s : Fin 3) :
    (∑ r : Fin 4, A r s) ≤ (27 / 10 : ℝ) := by
  fin_cases s
  · simpa using (show (∑ r : Fin 4, A r 0) ≤ (27 / 10 : ℝ) by
      rw [column_sum_zero]; norm_num)
  · simpa using (show (∑ r : Fin 4, A r 1) ≤ (27 / 10 : ℝ) by
      rw [column_sum_one]; norm_num)
  · simpa using (show (∑ r : Fin 4, A r 2) ≤ (27 / 10 : ℝ) by
      rw [column_sum_two])

noncomputable def utility (x : Fin 3 → ℝ) : ℝ :=
  ∑ s : Fin 3, weight s * Real.log (1 + x s)

noncomputable def utilityMaximum : ℝ :=
  ∑ s : Fin 3, weight s * Real.log 5

theorem utility_le_maximum (x : Fin 3 → ℝ)
    (hx : ∀ s, 0 ≤ x s ∧ x s ≤ 4) :
    utility x ≤ utilityMaximum := by
  unfold utility utilityMaximum
  apply Finset.sum_le_sum
  intro s _
  exact LogBestResponse.zero_price_best_response (weight s) (x s)
    (weight_pos s) (hx s).1 (hx s).2

theorem utility_at_four : utility (fun _ => 4) = utilityMaximum := by
  norm_num [utility, utilityMaximum]

theorem utility_at_zero : utility (fun _ => 0) = 0 := by
  simp [utility]

theorem utilityMaximum_pos : 0 < utilityMaximum := by
  unfold utilityMaximum
  apply Finset.sum_pos
  · intro s _
    exact mul_pos (weight_pos s) (Real.log_pos (by norm_num))
  · exact ⟨0, Finset.mem_univ 0⟩

noncomputable def certifiedB : ℝ :=
  (11 / 10 : ℝ) * utilityMaximum / (19 / 10 : ℝ)

theorem certifiedB_gt_slater_ratio :
    utilityMaximum / (19 / 10 : ℝ) < certifiedB := by
  have hratio : 0 < utilityMaximum / (19 / 10 : ℝ) :=
    div_pos utilityMaximum_pos (by norm_num)
  calc
    utilityMaximum / (19 / 10 : ℝ) <
        (11 / 10 : ℝ) * (utilityMaximum / (19 / 10 : ℝ)) := by nlinarith
    _ = certifiedB := by unfold certifiedB; ring

end IndirectMultipliers.SmallInstance
