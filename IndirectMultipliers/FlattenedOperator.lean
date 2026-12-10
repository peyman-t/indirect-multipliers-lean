import IndirectMultipliers.ProductFlatten
import IndirectMultipliers.ConcreteSaddleOperator
import Mathlib.LinearAlgebra.Pi

/-! Chain rule and coordinate extraction for the concrete separable Lagrangian
after flattening variable-dimension allocation blocks. -/

namespace IndirectMultipliers.FlattenedOperator

open IndirectMultipliers
open IndirectMultipliers.ProductAllocation
open IndirectMultipliers.ProductFlatten
open IndirectMultipliers.ConcreteSaddleOperator

variable {N m : ℕ} (d : Fin N → ℕ)

noncomputable def flatUtility (U : Allocation d → ℝ)
    (z : Fin (TotalDim d) → ℝ) : ℝ :=
  U (unflatten d z)

noncomputable def flatConstraint (g : Allocation d → Fin m → ℝ)
    (z : Fin (TotalDim d) → ℝ) (r : Fin m) : ℝ :=
  g (unflatten d z) r

theorem flattenedL_lagrangian
    (U : Allocation d → ℝ) (g : Allocation d → Fin m → ℝ)
    (z : Fin (TotalDim d) → ℝ) (lam : Fin m → ℝ) :
    flattenedL d (lagrangian U g) z lam =
      lagrangian (flatUtility d U) (flatConstraint d g) z lam := rfl

def coordinates {n : ℕ} (D : (Fin n → ℝ) →L[ℝ] ℝ) : Fin n → ℝ :=
  fun i => D (fun j => if i = j then 1 else 0)

theorem dotCLM_coordinates {n : ℕ}
    (D : (Fin n → ℝ) →L[ℝ] ℝ) :
    dotCLM (coordinates D) = D := by
  ext h
  have hrep := LinearMap.pi_apply_eq_sum_univ D.toLinearMap h
  simpa [coordinates, dotCLM_apply, ProjectedRegret.dot,
    smul_eq_mul, mul_comm] using hrep.symm

theorem flatUtility_hasFDerivAt
    (U : Allocation d → ℝ) (x : Allocation d)
    (DU : Allocation d →L[ℝ] ℝ)
    (hU : HasFDerivAt U DU x) :
    HasFDerivAt (flatUtility d U)
      (DU.comp (unflattenCLM d)) (flatten d x) := by
  have hU' : HasFDerivAt U DU (unflatten d (flatten d x)) := by
    simpa [unflatten_flatten] using hU
  simpa [flatUtility, unflattenCLM] using
    hU'.comp (flatten d x) (unflattenCLM d).hasFDerivAt

theorem flatConstraint_hasFDerivAt
    (g : Allocation d → Fin m → ℝ) (x : Allocation d)
    (r : Fin m) (Dg : Allocation d →L[ℝ] ℝ)
    (hg : HasFDerivAt (fun y => g y r) Dg x) :
    HasFDerivAt (fun z => flatConstraint d g z r)
      (Dg.comp (unflattenCLM d)) (flatten d x) := by
  have hg' : HasFDerivAt (fun y => g y r) Dg
      (unflatten d (flatten d x)) := by
    simpa [unflatten_flatten] using hg
  simpa [flatConstraint, unflattenCLM] using
    hg'.comp (flatten d x) (unflattenCLM d).hasFDerivAt

/-- The flat derivative of the paper's Lagrangian is exactly the coordinate
operator used by projected gradient descent. -/
theorem flat_lagrangian_hasFDerivAt_primal
    (U : Allocation d → ℝ) (g : Allocation d → Fin m → ℝ)
    (x : Allocation d) (lam : Fin m → ℝ)
    (DU : Allocation d →L[ℝ] ℝ)
    (Dg : Fin m → Allocation d →L[ℝ] ℝ)
    (hU : HasFDerivAt U DU x)
    (hg : ∀ r, HasFDerivAt (fun y => g y r) (Dg r) x) :
    HasFDerivAt
      (fun z => flattenedL d (lagrangian U g) z lam)
      (primalDerivative
        (coordinates (DU.comp (unflattenCLM d)))
        (fun r => coordinates ((Dg r).comp (unflattenCLM d))) lam)
      (flatten d x) := by
  have hUflat := flatUtility_hasFDerivAt d U x DU hU
  have hgflat (r : Fin m) :=
    flatConstraint_hasFDerivAt d g x r (Dg r) (hg r)
  have hUcoord : HasFDerivAt (flatUtility d U)
      (dotCLM (coordinates (DU.comp (unflattenCLM d))))
      (flatten d x) := by
    simpa only [dotCLM_coordinates] using hUflat
  have hgcoord (r : Fin m) :
      HasFDerivAt (fun z => flatConstraint d g z r)
        (dotCLM (coordinates ((Dg r).comp (unflattenCLM d))))
        (flatten d x) := by
    simpa only [dotCLM_coordinates] using hgflat r
  simpa only [flattenedL_lagrangian] using
    lagrangian_hasFDerivAt_primal
      (flatUtility d U) (flatConstraint d g) (flatten d x) lam
      (coordinates (DU.comp (unflattenCLM d)))
      (fun r => coordinates ((Dg r).comp (unflattenCLM d)))
      hUcoord hgcoord

theorem flat_lagrangian_hasFDerivAt_dual
    (U : Allocation d → ℝ) (g : Allocation d → Fin m → ℝ)
    (x : Allocation d) (lam : Fin m → ℝ) :
    HasFDerivAt
      (fun v => flattenedL d (lagrangian U g) (flatten d x) v)
      (dualDerivative (g x)) lam := by
  have h := lagrangian_hasFDerivAt_dual
    (flatUtility d U) (flatConstraint d g) (flatten d x) lam
  have hgval : flatConstraint d g (flatten d x) = g x := by
    funext r
    simp [flatConstraint, unflatten_flatten]
  rw [hgval] at h
  simpa only [flattenedL_lagrangian] using h

/-- The exact flat `hoperator` dot-product identity for the allocation
Lagrangian, with the gradients extracted from full allocation derivatives. -/
theorem flat_operator_identity
    (g : Allocation d → Fin m → ℝ)
    (DU : Allocation d →L[ℝ] ℝ)
    (Dg : Fin m → Allocation d →L[ℝ] ℝ)
    (x u : Allocation d) (lam v : Fin m → ℝ) :
    primalDerivative
      (coordinates (DU.comp (unflattenCLM d)))
      (fun r => coordinates ((Dg r).comp (unflattenCLM d))) lam
      (flatten d u - flatten d x) -
    dualDerivative (g x) (v - lam) =
    ProjectedRegret.dot
      (saddleOperator
        (coordinates (DU.comp (unflattenCLM d)))
        (fun r => coordinates ((Dg r).comp (unflattenCLM d)))
        (g x) lam)
      (fun k => Fin.append (flatten d x) lam k -
        Fin.append (flatten d u) v k) :=
  concrete_operator_identity
    (coordinates (DU.comp (unflattenCLM d)))
    (fun r => coordinates ((Dg r).comp (unflattenCLM d)))
    (g x) (flatten d x) (flatten d u) lam v

end IndirectMultipliers.FlattenedOperator
