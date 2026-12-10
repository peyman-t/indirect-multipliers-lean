import IndirectMultipliers.SmallInstance

/-! Rational checks of the six-resource, four-route synthetic inference case
given in the development appendix. -/

namespace IndirectMultipliers.AIInstance

open scoped BigOperators

noncomputable def A (r : Fin 6) (p : Fin 4) : ℝ :=
  match r.val, p.val with
  | 0, 0 => 1
  | 0, 2 => 9 / 5
  | 1, 1 => 1
  | 1, 3 => 9 / 5
  | 2, 0 => 4 / 5
  | 2, 2 => 3 / 2
  | 3, 1 => 4 / 5
  | 3, 3 => 3 / 2
  | 4, 1 => 3 / 5
  | 4, 3 => 11 / 10
  | 5, 0 => 9 / 10
  | 5, 1 => 11 / 10
  | 5, 2 => 3 / 2
  | 5, 3 => 17 / 10
  | _, _ => 0

noncomputable def capacity (r : Fin 6) : ℝ :=
  match r.val with
  | 0 => 4
  | 1 => 4
  | 2 => 3
  | 3 => 3
  | 4 => 2
  | 5 => 6
  | _ => 0

noncomputable def residual (x : Fin 4 → ℝ) (r : Fin 6) : ℝ :=
  (∑ p : Fin 4, A r p * x p) - capacity r

theorem A_nonneg (r : Fin 6) (p : Fin 4) : 0 ≤ A r p := by
  fin_cases r <;> fin_cases p <;> norm_num [A]

theorem capacities_ge_two (r : Fin 6) : (2 : ℝ) ≤ capacity r := by
  fin_cases r <;> norm_num [capacity]

theorem zero_strictly_feasible (r : Fin 6) :
    residual (fun _ => 0) r ≤ -2 := by
  simp [residual]
  exact capacities_ge_two r

theorem transfer_depends_only_on_B :
    A 4 0 = 0 ∧ A 4 2 = 0 ∧
      A 4 1 = (3 / 5 : ℝ) ∧ A 4 3 = (11 / 10 : ℝ) := by
  norm_num [A]

end IndirectMultipliers.AIInstance
