import IndirectMultipliers.SlaterDuality
import Mathlib.Analysis.Convex.Strong
import Mathlib.Tactic.Linarith

/-! Strong concavity of the concrete Lagrangian and quadratic growth at its
primal saddle point. -/

namespace IndirectMultipliers.StrongLagrangian

open Filter Topology
open IndirectMultipliers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subtracting a nonnegative weighted sum of convex constraints preserves
the strong concavity modulus of the utility. -/
theorem lagrangian_strongConcaveOn {m : ℕ}
    (X : Set E) (U : E → ℝ)
    (g : E → Fin m → ℝ)
    (lam : Fin m → ℝ) (mu : ℝ)
    (hU : StrongConcaveOn X mu U)
    (hg : ∀ r, ConvexOn ℝ X (fun x => g x r))
    (hlam : ∀ r, 0 ≤ lam r) :
    StrongConcaveOn X mu (fun x => lagrangian U g x lam) := by
  refine ⟨hU.1, ?_⟩
  intro x hx y hy a b ha hb hab
  let z := a • x + b • y
  have hterm (r : Fin m) :
      lam r * g z r ≤
        a * (lam r * g x r) + b * (lam r * g y r) := by
    have hc := (hg r).2 hx hy ha hb hab
    have hm := mul_le_mul_of_nonneg_left hc (hlam r)
    simp only [smul_eq_mul] at hm
    dsimp [z]
    nlinarith
  have hsum :
      (∑ r : Fin m, lam r * g z r) ≤
        a * (∑ r : Fin m, lam r * g x r) +
          b * (∑ r : Fin m, lam r * g y r) := by
    calc
      _ ≤ ∑ r : Fin m,
          (a * (lam r * g x r) + b * (lam r * g y r)) :=
        Finset.sum_le_sum (fun r _ => hterm r)
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hstrong := hU.2 hx hy ha hb hab
  dsimp [StrongConcaveOn, UniformConcaveOn] at hstrong
  change a • U x + b • U y +
      a * b * (mu / 2 * ‖x - y‖ ^ 2) ≤ U z at hstrong
  simp only [smul_eq_mul] at hstrong
  change a • lagrangian U g x lam + b • lagrangian U g y lam +
      a * b * (mu / 2 * ‖x - y‖ ^ 2) ≤ lagrangian U g z lam
  simp only [lagrangian, smul_eq_mul]
  nlinarith [hstrong, hsum]

end IndirectMultipliers.StrongLagrangian
