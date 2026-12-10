import IndirectMultipliers.RestrictedFeasibility

/-! Direct compact-Slater-to-feasibility corollary, with no saddle or
strong-growth inequality left as a premise. -/

namespace IndirectMultipliers.SlaterCorollary

open IndirectMultipliers
open IndirectMultipliers.RestrictedFeasibility

theorem exists_solution_with_restricted_gap_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (X : Set E) (hcompact : IsCompact X) (hconvex : Convex ℝ X)
    (U : E → ℝ) (hUcont : ContinuousOn U X)
    (hUconc : ConcaveOn ℝ X U)
    (g : E → Fin m → ℝ)
    (hgcont : ∀ r, ContinuousOn (fun x => g x r) X)
    (hgconv : ∀ r, ConvexOn ℝ X (fun x => g x r))
    (x₀ : E) (hx₀ : x₀ ∈ X)
    (sigma : ℝ) (hsigma : 0 < sigma)
    (hslater : ∀ r, g x₀ r ≤ -sigma)
    (Umax B : ℝ) (hUmax : ∀ x ∈ X, U x ≤ Umax)
    (hB : (Umax - U x₀) / sigma < B)
    (mu : ℝ) (hmu : 0 < mu)
    (hUstrong : StrongConcaveOn X mu U) :
    ∃ xstar ∈ X, (∀ r, g xstar r ≤ 0) ∧
      ∃ lamstar : Fin m → ℝ,
        (∀ r, 0 ≤ lamstar r ∧ lamstar r < B) ∧
        (∀ x ∈ X, ∀ lam : Fin m → ℝ,
          (∀ r, 0 ≤ lam r) →
          let gap := IndirectMultipliers.SaddleJensen.restrictedGap X
            (dualBox B) (lagrangian U g) x lam
          U xstar - U x ≤ gap ∧
            violationSum (g x) ≤
              gap / (B - (Umax - U x₀) / sigma) ∧
            ‖x - xstar‖ ^ 2 ≤ 2 * gap / mu) := by
  obtain ⟨xstar, hxstar, hfeasstar, lamstar, hbox,
      hsaddle, hstar_eq, _⟩ :=
    SlaterDuality.exists_saddle_in_restricted_box X hcompact hconvex
      U hUcont hUconc g hgcont hgconv x₀ hx₀ sigma hsigma hslater
      Umax B hUmax hB
  have hupper : lagrangian U g x₀ lamstar ≤ Umax :=
    (hsaddle x₀ hx₀).trans (hUmax xstar hxstar)
  have hsum := ConcreteSlater.multiplier_sum_le_slater_cap
    U g x₀ lamstar sigma Umax hsigma hslater
      (fun r => (hbox r).1) hupper
  have hC (r : Fin m) :
      0 ≤ lamstar r ∧ lamstar r ≤ (Umax - U x₀) / sigma := by
    refine ⟨(hbox r).1, ?_⟩
    have hcoord : lamstar r ≤ ∑ s : Fin m, lamstar s :=
      Finset.single_le_sum (fun s _ => (hbox s).1) (Finset.mem_univ r)
    exact hcoord.trans hsum
  have hCnonneg : 0 ≤ (Umax - U x₀) / sigma :=
    div_nonneg (sub_nonneg.mpr (hUmax x₀ hx₀)) hsigma.le
  have hBnonneg : 0 ≤ B :=
    le_trans hCnonneg (le_of_lt hB)
  refine ⟨xstar, hxstar, hfeasstar, lamstar, hbox, ?_⟩
  intro x hx lam hlam
  exact objective_feasibility_distance_from_restricted_gap X hcompact
    U g hUcont hgcont x hx xstar hxstar hfeasstar lam lamstar hlam
    ((Umax - U x₀) / sigma) B hBnonneg hB hC hsaddle hstar_eq
    mu hmu hUstrong hgconv

end IndirectMultipliers.SlaterCorollary
