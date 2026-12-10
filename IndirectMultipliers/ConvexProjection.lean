import IndirectMultipliers.EuclideanProjection
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Existence of the exact Euclidean projection onto a compact convex
finite-dimensional set, with the properties used by projected regret. -/

namespace IndirectMultipliers.ConvexProjection

open IndirectMultipliers.ProjectedRegret

theorem exists_variational_projection {d : ℕ}
    (Z : Set (Fin d → ℝ)) (hne : Z.Nonempty)
    (hcompact : IsCompact Z) (hconvex : Convex ℝ Z) :
    ∃ P : (Fin d → ℝ) → (Fin d → ℝ),
      (∀ a, P a ∈ Z) ∧
      (∀ a u, u ∈ Z →
        dot (fun i => a i - P a i) (fun i => u i - P a i) ≤ 0) := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
    EuclideanSpace.equiv (Fin d) ℝ
  let K : Set (EuclideanSpace ℝ (Fin d)) := e.symm '' Z
  have hKne : K.Nonempty := hne.image e.symm
  have hKcompact : IsCompact K := hcompact.image e.symm.continuous
  have hKconvex : Convex ℝ K := hconvex.linear_image e.symm.toLinearMap
  have hproj (a : Fin d → ℝ) :
      ∃ p ∈ K, ‖e.symm a - p‖ = ⨅ w : K, ‖e.symm a - w‖ :=
    exists_norm_eq_iInf_of_complete_convex hKne hKcompact.isComplete
      hKconvex (e.symm a)
  choose p hp_mem hp_min using hproj
  let P : (Fin d → ℝ) → (Fin d → ℝ) := fun a => e (p a)
  have hPmem (a : Fin d → ℝ) : P a ∈ Z := by
    rcases hp_mem a with ⟨u, hu, heq⟩
    change e (p a) ∈ Z
    rw [← heq]
    simpa using hu
  refine ⟨P, hPmem, ?_⟩
  intro a u hu
  have huK : e.symm u ∈ K := ⟨u, hu, rfl⟩
  have hinner :=
    (norm_eq_iInf_iff_real_inner_le_zero hKconvex (hp_mem a)).mp
      (hp_min a) (e.symm u) huK
  have hpa : p a = e.symm (P a) := by simp [P]
  rw [hpa, ← map_sub e.symm, ← map_sub e.symm] at hinner
  simpa [EuclideanSpace.inner_piLp_equiv_symm, dot, dotProduct,
    mul_comm] using hinner

/-- A projection meeting the exact fixed-point and squared-distance
nonexpansiveness premises of the projected regret theorem exists. -/
theorem exists_projection_for_projected_regret {d : ℕ}
    (Z : Set (Fin d → ℝ)) (hne : Z.Nonempty)
    (hcompact : IsCompact Z) (hconvex : Convex ℝ Z) :
    ∃ P : (Fin d → ℝ) → (Fin d → ℝ),
      (∀ a, P a ∈ Z) ∧
      (∀ a u, u ∈ Z →
        dot (fun i => a i - P a i) (fun i => u i - P a i) ≤ 0) ∧
      (∀ a c, sqDist (P a) (P c) ≤ sqDist a c) ∧
      (∀ u ∈ Z, P u = u) := by
  obtain ⟨P, hmem, hvar⟩ :=
    exists_variational_projection Z hne hcompact hconvex
  obtain ⟨hne', hfix⟩ :=
    IndirectMultipliers.EuclideanProjection.variational_projection_nonexpansive_and_fixed
      Z P hmem hvar
  exact ⟨P, hmem, hvar, hne', hfix⟩

end IndirectMultipliers.ConvexProjection
