import IndirectMultipliers.PrimalDual
import Mathlib.Tactic.Linarith

/-! The multiplier cap from the manuscript's concrete Slater point. -/

namespace IndirectMultipliers.ConcreteSlater

open IndirectMultipliers

/-- A strict Slater point and an upper bound on the optimal Lagrangian value
bound the sum of nonnegative optimal multiplier coordinates. -/
theorem multiplier_sum_le_slater_cap
    {X : Type*} {m : ℕ}
    (U : X → ℝ) (g : X → Fin m → ℝ)
    (x₀ : X) (lamstar : Fin m → ℝ)
    (sigma Umax : ℝ) (hsigma : 0 < sigma)
    (hslater : ∀ r, g x₀ r ≤ -sigma)
    (hlam : ∀ r, 0 ≤ lamstar r)
    (hupper : lagrangian U g x₀ lamstar ≤ Umax) :
    (∑ r : Fin m, lamstar r) ≤ (Umax - U x₀) / sigma := by
  have hterm (r : Fin m) :
      lamstar r * g x₀ r ≤ -(sigma * lamstar r) := by
    have h := mul_le_mul_of_nonneg_left (hslater r) (hlam r)
    nlinarith
  have hsum : (∑ r : Fin m, lamstar r * g x₀ r) ≤
      -(sigma * ∑ r : Fin m, lamstar r) := by
    calc
      _ ≤ ∑ r : Fin m, -(sigma * lamstar r) :=
        Finset.sum_le_sum (fun r _ => hterm r)
      _ = _ := by simp [Finset.mul_sum]
  have hlower : U x₀ + sigma * (∑ r : Fin m, lamstar r) ≤
      lagrangian U g x₀ lamstar := by
    unfold lagrangian
    linarith
  exact slater_multiplier_bound sigma Umax (U x₀)
    (∑ r : Fin m, lamstar r) hsigma (hlower.trans hupper)

/-- Choosing the box cap above the Slater bound places every optimal
multiplier coordinate strictly below the cap. -/
theorem multiplier_in_restricted_box
    {X : Type*} {m : ℕ}
    (U : X → ℝ) (g : X → Fin m → ℝ)
    (x₀ : X) (lamstar : Fin m → ℝ)
    (sigma Umax B : ℝ) (hsigma : 0 < sigma)
    (hslater : ∀ r, g x₀ r ≤ -sigma)
    (hlam : ∀ r, 0 ≤ lamstar r)
    (hupper : lagrangian U g x₀ lamstar ≤ Umax)
    (hB : (Umax - U x₀) / sigma < B) :
    ∀ r, 0 ≤ lamstar r ∧ lamstar r < B := by
  have hsum := multiplier_sum_le_slater_cap U g x₀ lamstar sigma Umax
    hsigma hslater hlam hupper
  intro r
  constructor
  · exact hlam r
  · have hcoord : lamstar r ≤ ∑ s : Fin m, lamstar s := by
      exact Finset.single_le_sum (fun s _ => hlam s) (Finset.mem_univ r)
    exact lt_of_le_of_lt (hcoord.trans hsum) hB

end IndirectMultipliers.ConcreteSlater
