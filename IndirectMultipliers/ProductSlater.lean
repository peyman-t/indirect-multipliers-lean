import IndirectMultipliers.ProductAllocation
import IndirectMultipliers.SlaterDuality

/-! Direct instantiation of Slater strong duality for the manuscript's finite
Cartesian allocation model, including variable block dimensions. -/

namespace IndirectMultipliers.ProductSlater

open IndirectMultipliers
open IndirectMultipliers.ProductAllocation

variable {N m : ℕ} (d : Fin N → ℕ)

def consumption
    (as : Fin m → ∀ s : Fin N, Block d s → ℝ)
    (c : Fin m → ℝ) (x : Allocation d) (r : Fin m) : ℝ :=
  separableConsumption d (as r) (c r) x

theorem exists_product_saddle_in_restricted_box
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
    (hB : (Umax - separableUtility d Us x₀) / sigma < B) :
    ∃ xstar ∈ allocationSet d Xs,
      (∀ r, consumption d as c xstar r ≤ 0) ∧
      ∃ lamstar : Fin m → ℝ,
        (∀ r, 0 ≤ lamstar r ∧ lamstar r < B) ∧
        (∀ x ∈ allocationSet d Xs,
          lagrangian (separableUtility d Us) (consumption d as c)
            x lamstar ≤ separableUtility d Us xstar) ∧
        lagrangian (separableUtility d Us) (consumption d as c)
          xstar lamstar = separableUtility d Us xstar ∧
        (∀ v : Fin m → ℝ, (∀ r, 0 ≤ v r ∧ v r ≤ B) →
          separableUtility d Us xstar ≤
            lagrangian (separableUtility d Us) (consumption d as c)
              xstar v) := by
  exact SlaterDuality.exists_saddle_in_restricted_box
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
    x₀ hx₀ sigma hsigma hslater Umax B hUmax hB

end IndirectMultipliers.ProductSlater
