import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace IndirectMultipliers.NoUnbiased

open Polynomial
open scoped Topology

/-- A polynomial cannot satisfy the logarithmic price identity on any
nonempty interval inside `(0,1)`. This is the analytic obstruction in the
paper's fixed-length unbiased-decoder theorem. -/
theorem no_polynomial_log_relation (P : ℝ[X]) (β a b : ℝ)
    (hab : a < b) (hb : b < 1) :
    ¬ ∀ x ∈ Set.Ioo a b, β * P.eval x + Real.log (1 - x) = 0 := by
  intro hrel
  let Q : ℝ[X] := C β * P.derivative * (C 1 - X)
  have hQ : ∀ x ∈ Set.Ioo a b, Q.eval x = 1 := by
    intro x hx
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hneigh : Set.Ioo a b ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
    have hev : (fun y : ℝ => β * P.eval y + Real.log (1 - y)) =ᶠ[𝓝 x]
        (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [hneigh] with y hy
      exact hrel y hy
    have hd : HasDerivAt (fun y : ℝ => β * P.eval y + Real.log (1 - y))
        (β * P.derivative.eval x - (1 - x)⁻¹) x := by
      convert ((P.hasDerivAt x).const_mul β).add
        (((hasDerivAt_id x).const_sub 1).log hx1) using 1
      simp [id]
      ring
    have hd0 : HasDerivAt (fun _ : ℝ => (0 : ℝ))
        (β * P.derivative.eval x - (1 - x)⁻¹) x :=
      hd.congr_of_eventuallyEq hev.symm
    have hder : β * P.derivative.eval x - (1 - x)⁻¹ = 0 :=
      hd0.unique (hasDerivAt_const x (0 : ℝ))
    have hmul : β * P.derivative.eval x * (1 - x) = 1 := by
      have heq : β * P.derivative.eval x = (1 - x)⁻¹ := by linarith
      rw [heq]
      field_simp
    simpa [Q] using hmul
  have hinf : Set.Infinite {x : ℝ | Q.eval x = (C 1 : ℝ[X]).eval x} :=
    (Set.Ioo_infinite hab).mono (by
      intro x hx
      simpa using hQ x hx)
  have hpoly : Q = C 1 := Polynomial.eq_of_infinite_eval_eq Q (C 1) hinf
  have hcontra := congrArg (Polynomial.eval (1 : ℝ)) hpoly
  norm_num [Q] at hcontra

/-- The paper's target price cannot be the expectation polynomial of a
finite fixed-scale binary estimator on an interval. -/
theorem no_polynomial_unbiased (P : ℝ[X]) (β a b : ℝ)
    (hβ : β ≠ 0) (hab : a < b) (hb : b < 1) :
    ¬ ∀ x ∈ Set.Ioo a b, P.eval x = -Real.log (1 - x) / β := by
  intro h
  apply no_polynomial_log_relation P β a b hab hb
  intro x hx
  have := h x hx
  field_simp [hβ] at this ⊢
  linarith

private def countMarks {n : ℕ} (bits : Fin n → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun i => bits i = true)).card

/-- Exact expectation of a statistic of `n` independent Bernoulli marks,
written as a finite sum over all bit strings. -/
def binaryExpectation {n : ℕ} (est : (Fin n → Bool) → ℝ) (p : ℝ) : ℝ :=
  ∑ bits : Fin n → Bool,
    est bits * p ^ countMarks bits * (1 - p) ^ (n - countMarks bits)

/-- The finite-sample expectation is a polynomial in the mark probability. -/
noncomputable def expectationPolynomial {n : ℕ} (est : (Fin n → Bool) → ℝ) : ℝ[X] :=
  ∑ bits : Fin n → Bool,
    C (est bits) * X ^ countMarks bits * (C 1 - X) ^ (n - countMarks bits)

theorem expectationPolynomial_eval {n : ℕ} (est : (Fin n → Bool) → ℝ) (p : ℝ) :
    (expectationPolynomial est).eval p = binaryExpectation est p := by
  simp [expectationPolynomial, binaryExpectation, Polynomial.eval_finset_sum,
    Polynomial.eval_mul, Polynomial.eval_pow]

/-- No fixed-length binary estimator with finite conditional means can be
unbiased for the log price on a nontrivial probability interval. The
conditional means are supplied as `est` for each of the `2^n` bit strings. -/
theorem no_unbiased_fixed_length (n : ℕ) (est : (Fin n → Bool) → ℝ)
    (β a b : ℝ) (hβ : β ≠ 0) (hab : a < b) (hb : b < 1) :
    ¬ ∀ p ∈ Set.Ioo a b,
      binaryExpectation est p = -Real.log (1 - p) / β := by
  intro h
  apply no_polynomial_unbiased (expectationPolynomial est) β a b hβ hab hb
  intro p hp
  rw [expectationPolynomial_eval]
  exact h p hp

end IndirectMultipliers.NoUnbiased
