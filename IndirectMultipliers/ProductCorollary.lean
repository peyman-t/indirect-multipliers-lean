import IndirectMultipliers.ProductSlater
import IndirectMultipliers.SlaterCorollary

/-! Feasibility and distance corollary specialized to heterogeneous finite
Cartesian allocation blocks. -/

namespace IndirectMultipliers.ProductCorollary

open IndirectMultipliers
open IndirectMultipliers.ProductAllocation
open IndirectMultipliers.ProductSlater
open IndirectMultipliers.RestrictedFeasibility

variable {N m : ℕ} (d : Fin N → ℕ)

theorem exists_product_solution_with_gap_bounds
    (Xs : ∀ s : Fin N, Set (Block d s))
    (hcompact : ∀ s, IsCompact (Xs s))
    (hconvex : ∀ s, Convex ℝ (Xs s))
    (Us : ∀ s : Fin N, Block d s → ℝ)
    (hUcont : ∀ s, ContinuousOn (Us s) (Xs s))
    (hUconc : ∀ s, ConcaveOn ℝ (Xs s) (Us s))
    (as : Fin m → ∀ s : Fin N, Block d s → ℝ)
    (c : Fin m → ℝ)
    (hacont : ∀ r s, ContinuousOn (as r s) (Xs s))
    (haconv : ∀ r s, ConvexOn ℝ (Xs s) (as r s))
    (x₀ : Allocation d) (hx₀ : x₀ ∈ allocationSet d Xs)
    (sigma : ℝ) (hsigma : 0 < sigma)
    (hslater : ∀ r, consumption d as c x₀ r ≤ -sigma)
    (Umax B : ℝ)
    (hUmax : ∀ x ∈ allocationSet d Xs,
      separableUtility d Us x ≤ Umax)
    (hB : (Umax - separableUtility d Us x₀) / sigma < B)
    (mu : ℝ) (hmu : 0 < mu)
    (hUstrong : StrongConcaveOn (allocationSet d Xs) mu
      (separableUtility d Us)) :
    ∃ xstar ∈ allocationSet d Xs,
      (∀ r, consumption d as c xstar r ≤ 0) ∧
      ∃ lamstar : Fin m → ℝ,
        (∀ r, 0 ≤ lamstar r ∧ lamstar r < B) ∧
        (∀ x ∈ allocationSet d Xs, ∀ lam : Fin m → ℝ,
          (∀ r, 0 ≤ lam r) →
          let gap := SaddleJensen.restrictedGap (allocationSet d Xs)
            (dualBox B)
            (lagrangian (separableUtility d Us) (consumption d as c))
            x lam
          separableUtility d Us xstar - separableUtility d Us x ≤ gap ∧
            violationSum (consumption d as c x) ≤
              gap / (B - (Umax - separableUtility d Us x₀) / sigma) ∧
            ‖x - xstar‖ ^ 2 ≤ 2 * gap / mu) := by
  exact SlaterCorollary.exists_solution_with_restricted_gap_bounds
    (allocationSet d Xs)
    (allocationSet_compact d Xs hcompact)
    (allocationSet_convex d Xs hconvex)
    (separableUtility d Us)
    (separableUtility_continuousOn d Xs Us hUcont)
    (separableUtility_concaveOn d Xs Us hconvex hUconc)
    (consumption d as c)
    (fun r => separableConsumption_continuousOn d Xs (as r) (c r)
      (hacont r))
    (fun r => separableConsumption_convexOn d Xs (as r) (c r)
      hconvex (haconv r))
    x₀ hx₀ sigma hsigma hslater Umax B hUmax hB mu hmu hUstrong

end IndirectMultipliers.ProductCorollary
