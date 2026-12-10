import IndirectMultipliers.ProductAllocation
import IndirectMultipliers.ProductSlater
import IndirectMultipliers.FlattenedOperator
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Full allocation and flattened derivatives assembled from the manuscript's
per-block differentiability assumptions. -/

namespace IndirectMultipliers.ProductDifferentiability

open IndirectMultipliers
open IndirectMultipliers.ProductAllocation
open IndirectMultipliers.ProductFlatten
open IndirectMultipliers.FlattenedOperator
open IndirectMultipliers.ConcreteSaddleOperator

variable {N m : ℕ} (d : Fin N → ℕ)

noncomputable def fullDerivative
    (D : ∀ s : Fin N, Block d s →L[ℝ] ℝ) :
    Allocation d →L[ℝ] ℝ :=
  ∑ s : Fin N, (D s).comp (ContinuousLinearMap.proj s)

theorem separableUtility_hasFDerivAt
    (Us : ∀ s : Fin N, Block d s → ℝ)
    (DUs : ∀ s : Fin N, Block d s →L[ℝ] ℝ)
    (x : Allocation d)
    (hUs : ∀ s, HasFDerivAt (Us s) (DUs s) (x s)) :
    HasFDerivAt (separableUtility d Us) (fullDerivative d DUs) x := by
  have hterm (s : Fin N) :
      HasFDerivAt (fun y : Allocation d => Us s (y s))
        ((DUs s).comp (ContinuousLinearMap.proj s)) x := by
    let pr : Allocation d →L[ℝ] Block d s :=
      ContinuousLinearMap.proj s
    have hproj : HasFDerivAt (fun y : Allocation d => y s)
        pr x := by
      simpa [pr] using (pr.hasFDerivAt (x := x))
    simpa [pr] using (hUs s).comp x hproj
  simpa [separableUtility, fullDerivative] using
    (HasFDerivAt.sum (fun s (_ : s ∈ (Finset.univ : Finset (Fin N))) =>
      hterm s))

theorem separableConsumption_hasFDerivAt
    (as : ∀ s : Fin N, Block d s → ℝ) (c : ℝ)
    (Das : ∀ s : Fin N, Block d s →L[ℝ] ℝ)
    (x : Allocation d)
    (has : ∀ s, HasFDerivAt (as s) (Das s) (x s)) :
    HasFDerivAt (separableConsumption d as c)
      (fullDerivative d Das) x := by
  have hsum := separableUtility_hasFDerivAt d as Das x has
  change HasFDerivAt (fun y : Allocation d =>
    separableUtility d as y - c) (fullDerivative d Das) x
  exact (hasFDerivAt_sub_const_iff c).2 hsum

noncomputable def fullConstraintDerivative
    (Da : Fin m → ∀ s : Fin N, Block d s →L[ℝ] ℝ)
    (r : Fin m) : Allocation d →L[ℝ] ℝ :=
  fullDerivative d (Da r)

/-- Every local block derivative contributes to the exact flat primal
Fréchet derivative of the concrete product Lagrangian. -/
theorem product_flat_lagrangian_hasFDerivAt_primal
    (Us : ∀ s : Fin N, Block d s → ℝ)
    (as : Fin m → ∀ s : Fin N, Block d s → ℝ)
    (c : Fin m → ℝ)
    (DUs : ∀ s : Fin N, Block d s →L[ℝ] ℝ)
    (Das : Fin m → ∀ s : Fin N, Block d s →L[ℝ] ℝ)
    (x : Allocation d) (lam : Fin m → ℝ)
    (hUs : ∀ s, HasFDerivAt (Us s) (DUs s) (x s))
    (has : ∀ r s, HasFDerivAt (as r s) (Das r s) (x s)) :
    HasFDerivAt
      (fun z => flattenedL d
        (lagrangian (separableUtility d Us)
          (ProductSlater.consumption d as c)) z lam)
      (primalDerivative
        (coordinates ((fullDerivative d DUs).comp (unflattenCLM d)))
        (fun r => coordinates
          ((fullConstraintDerivative d Das r).comp (unflattenCLM d)))
        lam)
      (flatten d x) := by
  have hUfull := separableUtility_hasFDerivAt d Us DUs x hUs
  have hgfull (r : Fin m) :
      HasFDerivAt
        (fun y => ProductSlater.consumption d as c y r)
        (fullConstraintDerivative d Das r) x := by
    simpa [ProductSlater.consumption, fullConstraintDerivative] using
      separableConsumption_hasFDerivAt d (as r) (c r)
        (Das r) x (has r)
  exact FlattenedOperator.flat_lagrangian_hasFDerivAt_primal d
    (separableUtility d Us) (ProductSlater.consumption d as c)
    x lam (fullDerivative d DUs) (fullConstraintDerivative d Das)
    hUfull hgfull

end IndirectMultipliers.ProductDifferentiability
