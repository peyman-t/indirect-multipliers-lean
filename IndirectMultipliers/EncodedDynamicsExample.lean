import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum

/-! The development appendix's warning about a smooth nonnegative encoding of
dual prices and the resulting absorbing zero-price equilibrium. -/

namespace IndirectMultipliers.EncodedDynamicsExample

theorem zero_of_nonnegative_smooth_encoding
    (f : ℝ → ℝ) (p : ℝ) (hderiv : HasDerivAt f (deriv f p) p)
    (hpos : ∀ y, 0 ≤ f y) (hzero : f p = 0) : deriv f p = 0 := by
  have hmin : IsLocalMin f p :=
    Filter.Eventually.of_forall (fun y => by rw [hzero]; exact hpos y)
  exact hmin.hasDerivAt_eq_zero hderiv

theorem encoded_dual_chain_rule (priceDerivative constraint pdot : ℝ)
    (hpdot : pdot = priceDerivative * constraint) :
    priceDerivative * pdot = priceDerivative ^ 2 * constraint := by
  rw [hpdot]
  ring

def primalVelocity (x p : ℝ) : ℝ := 1 - x - p ^ 2
def encodedDualVelocity (x p : ℝ) : ℝ := 2 * p * x
def constraintResidual (x : ℝ) : ℝ := x

theorem infeasible_absorbing_equilibrium :
    primalVelocity 1 0 = 0 ∧
      encodedDualVelocity 1 0 = 0 ∧
      0 < constraintResidual 1 := by
  norm_num [primalVelocity, encodedDualVelocity, constraintResidual]

end IndirectMultipliers.EncodedDynamicsExample
