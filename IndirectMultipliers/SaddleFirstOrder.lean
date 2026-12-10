import Mathlib.Analysis.Convex.Deriv

/-! The scalar directional-derivative step behind the saddle first-order
comparison used in the convergence theorem. -/

namespace IndirectMultipliers.SaddleFirstOrder

theorem concave_endpoint_le_derivative
    (f : ℝ → ℝ) (d : ℝ)
    (hconcave : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f)
    (hderiv : HasDerivAt f d 0) :
    f 1 - f 0 ≤ d := by
  have h := hconcave.slope_le_of_hasDerivAt
    (x := 0) (y := 1) (by simp) (by simp) (by norm_num) hderiv
  simpa [slope_def_field] using h

theorem convex_derivative_le_endpoint
    (f : ℝ → ℝ) (d : ℝ)
    (hconvex : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f)
    (hderiv : HasDerivAt f d 0) :
    d ≤ f 1 - f 0 := by
  have h := hconvex.le_slope_of_hasDerivAt
    (x := 0) (y := 1) (by simp) (by simp) (by norm_num) hderiv
  simpa [slope_def_field] using h

/-- For a primal line and a dual line through the same saddle point, concavity
and convexity bound their endpoint difference by the directional derivatives. -/
theorem saddle_lines_first_order
    (primal dual : ℝ → ℝ) (dp dd : ℝ)
    (hbase : primal 0 = dual 0)
    (hprimal : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) primal)
    (hdual : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) dual)
    (hpderiv : HasDerivAt primal dp 0)
    (hdderiv : HasDerivAt dual dd 0) :
    primal 1 - dual 1 ≤ dp - dd := by
  have hp := concave_endpoint_le_derivative primal dp hprimal hpderiv
  have hd := convex_derivative_le_endpoint dual dd hdual hdderiv
  linarith

end IndirectMultipliers.SaddleFirstOrder
