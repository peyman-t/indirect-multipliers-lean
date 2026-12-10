import IndirectMultipliers.SaddleFirstOrder
import IndirectMultipliers.ProjectedRegret
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-! Directional-derivative form of the concave-convex saddle first-order bound. -/

namespace IndirectMultipliers.SaddleDirectional

open IndirectMultipliers.SaddleFirstOrder
open IndirectMultipliers.ProjectedRegret

variable {E H : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem hasDerivAt_line_of_hasFDerivAt
    (f : E → ℝ) (x u : E) (f' : E →L[ℝ] ℝ)
    (hf : HasFDerivAt f f' x) :
    HasDerivAt (fun a : ℝ => f (AffineMap.lineMap x u a))
      (f' (u - x)) 0 := by
  have hline : HasDerivAt (AffineMap.lineMap x u : ℝ → E)
      (u - x) (0 : ℝ) := AffineMap.hasDerivAt_lineMap
  have h := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hf hline (by simp)
  simpa only [Function.comp_def] using h

theorem saddle_first_order_of_line_derivatives
    (X : Set E) (Λ : Set H) (L : E → H → ℝ)
    (hXconvex : Convex ℝ X) (hΛconvex : Convex ℝ Λ)
    (hconcave : ∀ v ∈ Λ, ConcaveOn ℝ X (fun y => L y v))
    (hconvex : ∀ u ∈ X, ConvexOn ℝ Λ (fun v => L u v))
    (x u : E) (hx : x ∈ X) (hu : u ∈ X)
    (lam v : H) (hlam : lam ∈ Λ) (hv : v ∈ Λ)
    (dp dd : ℝ)
    (hpderiv : HasDerivAt
      (fun a : ℝ => L (AffineMap.lineMap x u a) lam) dp 0)
    (hdderiv : HasDerivAt
      (fun a : ℝ => L x (AffineMap.lineMap lam v a)) dd 0) :
    L u lam - L x v ≤ dp - dd := by
  have hsegX : Set.Icc (0 : ℝ) 1 ⊆
      (AffineMap.lineMap x u) ⁻¹' X := by
    intro a ha
    change AffineMap.lineMap x u a ∈ X
    rw [AffineMap.lineMap_apply_module]
    exact hXconvex hx hu (sub_nonneg.mpr ha.2) ha.1 (by ring)
  have hsegΛ : Set.Icc (0 : ℝ) 1 ⊆
      (AffineMap.lineMap lam v) ⁻¹' Λ := by
    intro a ha
    change AffineMap.lineMap lam v a ∈ Λ
    rw [AffineMap.lineMap_apply_module]
    exact hΛconvex hlam hv (sub_nonneg.mpr ha.2) ha.1 (by ring)
  have hpconcave : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun a : ℝ => L (AffineMap.lineMap x u a) lam) := by
    exact ((hconcave lam hlam).comp_affineMap (AffineMap.lineMap x u)).subset
      hsegX (convex_Icc (0 : ℝ) 1)
  have hdconvex : ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun a : ℝ => L x (AffineMap.lineMap lam v a)) := by
    exact ((hconvex x hx).comp_affineMap (AffineMap.lineMap lam v)).subset
      hsegΛ (convex_Icc (0 : ℝ) 1)
  have h := saddle_lines_first_order
    (fun a : ℝ => L (AffineMap.lineMap x u a) lam)
    (fun a : ℝ => L x (AffineMap.lineMap lam v a))
    dp dd (by simp) hpconcave hdconvex hpderiv hdderiv
  simpa only [AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one] using h

/-- The manuscript's pointwise saddle inequality in Fréchet-derivative form.
The finite-dimensional operator coordinates are obtained by expanding the two
continuous-linear-map evaluations. -/
theorem saddle_first_order_of_fderiv
    (X : Set E) (Λ : Set H) (L : E → H → ℝ)
    (hXconvex : Convex ℝ X) (hΛconvex : Convex ℝ Λ)
    (hconcave : ∀ v ∈ Λ, ConcaveOn ℝ X (fun y => L y v))
    (hconvex : ∀ u ∈ X, ConvexOn ℝ Λ (fun v => L u v))
    (x u : E) (hx : x ∈ X) (hu : u ∈ X)
    (lam v : H) (hlam : lam ∈ Λ) (hv : v ∈ Λ)
    (gx : E →L[ℝ] ℝ) (gLam : H →L[ℝ] ℝ)
    (hgx : HasFDerivAt (fun y => L y lam) gx x)
    (hgLam : HasFDerivAt (fun w => L x w) gLam lam) :
    L u lam - L x v ≤ gx (u - x) - gLam (v - lam) := by
  exact saddle_first_order_of_line_derivatives X Λ L hXconvex hΛconvex
    hconcave hconvex x u hx hu lam v hlam hv
    (gx (u - x)) (gLam (v - lam))
    (hasDerivAt_line_of_hasFDerivAt (fun y => L y lam) x u gx hgx)
    (hasDerivAt_line_of_hasFDerivAt (fun w => L x w) lam v gLam hgLam)

/-- With the manuscript's saddle operator encoded in finite coordinates, the
Fréchet first-order inequality has exactly the dot-product form used by the
projected-regret proof. -/
theorem saddle_first_order_dot_of_fderiv
    {d : ℕ} (X : Set E) (Λ : Set H) (L : E → H → ℝ)
    (hXconvex : Convex ℝ X) (hΛconvex : Convex ℝ Λ)
    (hconcave : ∀ v ∈ Λ, ConcaveOn ℝ X (fun y => L y v))
    (hconvex : ∀ u ∈ X, ConvexOn ℝ Λ (fun v => L u v))
    (x u : E) (hx : x ∈ X) (hu : u ∈ X)
    (lam v : H) (hlam : lam ∈ Λ) (hv : v ∈ Λ)
    (gx : E →L[ℝ] ℝ) (gLam : H →L[ℝ] ℝ)
    (hgx : HasFDerivAt (fun y => L y lam) gx x)
    (hgLam : HasFDerivAt (fun w => L x w) gLam lam)
    (F z : Fin d → ℝ) (encode : E → H → Fin d → ℝ)
    (hoperator : gx (u - x) - gLam (v - lam) =
      dot F (fun i => z i - encode u v i)) :
    L u lam - L x v ≤ dot F (fun i => z i - encode u v i) := by
  rw [← hoperator]
  exact saddle_first_order_of_fderiv X Λ L hXconvex hΛconvex
    hconcave hconvex x u hx hu lam v hlam hv gx gLam hgx hgLam

end IndirectMultipliers.SaddleDirectional
