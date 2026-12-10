import IndirectMultipliers.Optimization
import Mathlib.Data.Real.Archimedean
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith

/-!
The objective and feasibility part of the manuscript's saddle-gap corollary,
with the saddle inequalities stated explicitly. This does not prove existence
of a saddle point or the stochastic finite-time gap estimate.
-/

namespace IndirectMultipliers

open scoped BigOperators

def lagrangian {X : Type*} {m : ℕ} (U : X → ℝ) (g : X → Fin m → ℝ)
    (x : X) (v : Fin m → ℝ) : ℝ :=
  U x - ∑ i, v i * g x i

noncomputable def restrictedGap {X : Type*} {m : ℕ} (U : X → ℝ)
    (g : X → Fin m → ℝ) (x : X) (lam : Fin m → ℝ) (B : ℝ) : ℝ :=
  sSup (Set.range (fun u : X => lagrangian U g u lam)) -
    (U x - B * violationSum (g x))

theorem violationSum_nonneg {m : ℕ} (g : Fin m → ℝ) :
    0 ≤ violationSum g := by
  unfold violationSum
  apply Finset.sum_nonneg
  intro i _
  exact le_max_right _ _

theorem restricted_gap_lower_bound {X : Type*} {m : ℕ}
    (U : X → ℝ) (g : X → Fin m → ℝ)
    (x xstar : X) (lam : Fin m → ℝ) (B : ℝ)
    (hbound : BddAbove (Set.range (fun u : X => lagrangian U g u lam)))
    (hlam : ∀ i, 0 ≤ lam i)
    (hfeas : ∀ i, g xstar i ≤ 0) :
    U xstar - U x + B * violationSum (g x) ≤
      restrictedGap U g x lam B := by
  have hsup : lagrangian U g xstar lam ≤
      sSup (Set.range (fun u : X => lagrangian U g u lam)) :=
    le_csSup hbound ⟨xstar, rfl⟩
  have hsum : (∑ i, lam i * g xstar i) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    exact mul_nonpos_of_nonneg_of_nonpos (hlam i) (hfeas i)
  change U xstar - (∑ i, lam i * g xstar i) ≤
    sSup (Set.range (fun u : X => lagrangian U g u lam)) at hsup
  unfold restrictedGap
  linarith

theorem objective_and_feasibility_from_gap {X : Type*} {m : ℕ}
    (U : X → ℝ) (g : X → Fin m → ℝ)
    (x xstar : X) (lam lamstar : Fin m → ℝ)
    (B multiplierMax : ℝ)
    (hbound : BddAbove (Set.range (fun u : X => lagrangian U g u lam)))
    (hlam : ∀ i, 0 ≤ lam i)
    (hfeas : ∀ i, g xstar i ≤ 0)
    (hlamstar : ∀ i, 0 ≤ lamstar i ∧ lamstar i ≤ multiplierMax)
    (hsaddle : ∀ u, lagrangian U g u lamstar ≤ U xstar)
    (hB : 0 ≤ B)
    (hcap : multiplierMax < B) :
    U xstar - U x ≤ restrictedGap U g x lam B ∧
      violationSum (g x) ≤
        restrictedGap U g x lam B / (B - multiplierMax) := by
  have hgap := restricted_gap_lower_bound U g x xstar lam B hbound hlam hfeas
  have hprice := box_dual_cost_le_penalty (g x) lamstar multiplierMax hlamstar
  have hduality : -(multiplierMax * violationSum (g x)) ≤ U xstar - U x := by
    have hs := hsaddle x
    unfold lagrangian at hs
    linarith
  constructor
  · exact objective_deficit_from_gap B (violationSum (g x))
      (restrictedGap U g x lam B) (U xstar - U x)
      hB (violationSum_nonneg (g x)) hgap
  · exact feasibility_from_gap B multiplierMax (violationSum (g x))
      (restrictedGap U g x lam B) (U xstar - U x) hcap hgap hduality

theorem squared_distance_from_restricted_gap
    {E : Type*} [NormedAddCommGroup E] {m : ℕ}
    (U : E → ℝ) (g : E → Fin m → ℝ)
    (x xstar : E) (lam lamstar : Fin m → ℝ)
    (B multiplierMax mu : ℝ)
    (hbound : BddAbove (Set.range (fun u : E => lagrangian U g u lam)))
    (hlam : ∀ i, 0 ≤ lam i)
    (hfeas : ∀ i, g xstar i ≤ 0)
    (hlamstar : ∀ i, 0 ≤ lamstar i ∧ lamstar i ≤ multiplierMax)
    (hsaddle : ∀ u, lagrangian U g u lamstar ≤ U xstar)
    (hcap : multiplierMax < B) (hmu : 0 < mu)
    (hstrong : mu * ‖x - xstar‖ ^ 2 / 2 ≤
      lagrangian U g xstar lamstar - lagrangian U g x lamstar) :
    ‖x - xstar‖ ^ 2 ≤ 2 * restrictedGap U g x lam B / mu := by
  have hgap := restricted_gap_lower_bound U g x xstar lam B hbound hlam hfeas
  have hv : ∀ i, 0 ≤ lamstar i ∧ lamstar i ≤ B := by
    intro i
    exact ⟨(hlamstar i).1, (hlamstar i).2.trans (le_of_lt hcap)⟩
  have hprice := box_dual_cost_le_penalty (g x) lamstar B hv
  have hsumstar : (∑ i, lamstar i * g xstar i) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    exact mul_nonpos_of_nonneg_of_nonpos (hlamstar i).1 (hfeas i)
  have hstar : lagrangian U g xstar lamstar = U xstar := by
    have hle := hsaddle xstar
    unfold lagrangian at hle ⊢
    linarith
  have hLx : U x - B * violationSum (g x) ≤ lagrangian U g x lamstar := by
    unfold lagrangian
    linarith
  have hdom : lagrangian U g xstar lamstar - lagrangian U g x lamstar ≤
      restrictedGap U g x lam B := by
    rw [hstar]
    linarith
  exact distance_from_gap mu (restrictedGap U g x lam B)
    (‖x - xstar‖ ^ 2) hmu (hstrong.trans hdom)

end IndirectMultipliers
