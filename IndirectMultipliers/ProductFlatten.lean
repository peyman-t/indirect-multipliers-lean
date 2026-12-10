import IndirectMultipliers.ProductAllocation
import IndirectMultipliers.SaddleJensen
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic

/-! Flattening variable-dimension finite allocation blocks to one `Fin`
coordinate vector, preserving compactness, convexity, and the restricted gap. -/

namespace IndirectMultipliers.ProductFlatten

open IndirectMultipliers.ProductAllocation

variable {N : ℕ} (d : Fin N → ℕ)

abbrev Index := Σ s : Fin N, Fin (d s)
abbrev TotalDim := Fintype.card (Index d)

noncomputable def indexEquiv : Index d ≃ Fin (TotalDim d) :=
  Fintype.equivFin (Index d)

noncomputable def flatten (x : Allocation d) : Fin (TotalDim d) → ℝ :=
  fun i => x ((indexEquiv d).symm i).1 ((indexEquiv d).symm i).2

noncomputable def unflatten (z : Fin (TotalDim d) → ℝ) : Allocation d :=
  fun s j => z (indexEquiv d ⟨s, j⟩)

theorem unflatten_flatten (x : Allocation d) :
    unflatten d (flatten d x) = x := by
  funext s j
  change x ((indexEquiv d).symm ((indexEquiv d) ⟨s, j⟩)).1
    ((indexEquiv d).symm ((indexEquiv d) ⟨s, j⟩)).2 = x s j
  rw [(indexEquiv d).symm_apply_apply ⟨s, j⟩]

theorem flatten_unflatten (z : Fin (TotalDim d) → ℝ) :
    flatten d (unflatten d z) = z := by
  funext i
  simp [unflatten, flatten]

theorem flatten_continuous : Continuous (flatten d) := by
  apply continuous_pi
  intro i
  exact (continuous_apply ((indexEquiv d).symm i).2).comp
    (continuous_apply ((indexEquiv d).symm i).1)

theorem unflatten_continuous : Continuous (unflatten d) := by
  apply continuous_pi
  intro s
  apply continuous_pi
  intro j
  exact continuous_apply (indexEquiv d ⟨s, j⟩)

noncomputable def unflattenCLM :
    (Fin (TotalDim d) → ℝ) →L[ℝ] Allocation d where
  toFun := unflatten d
  map_add' := by
    intro x y
    funext s j
    simp [unflatten, Pi.add_apply]
  map_smul' := by
    intro a x
    funext s j
    simp [unflatten, Pi.smul_apply]
  cont := unflatten_continuous d

noncomputable def flattenCLM :
    Allocation d →L[ℝ] (Fin (TotalDim d) → ℝ) where
  toFun := flatten d
  map_add' := by
    intro x y
    funext i
    simp [flatten, Pi.add_apply]
  map_smul' := by
    intro a x
    funext i
    simp [flatten, Pi.smul_apply]
  cont := flatten_continuous d

def flattenedSet (X : Set (Allocation d)) :
    Set (Fin (TotalDim d) → ℝ) := flatten d '' X

theorem flattenedSet_compact (X : Set (Allocation d))
    (hcompact : IsCompact X) : IsCompact (flattenedSet d X) :=
  hcompact.image (flatten_continuous d)

theorem flattenedSet_convex (X : Set (Allocation d))
    (hconvex : Convex ℝ X) : Convex ℝ (flattenedSet d X) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hconvex hx hy ha hb hab, ?_⟩
  funext i
  simp [flatten, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

noncomputable def flattenedL {m : ℕ}
    (L : Allocation d → (Fin m → ℝ) → ℝ)
    (z : Fin (TotalDim d) → ℝ) (v : Fin m → ℝ) : ℝ :=
  L (unflatten d z) v

theorem flattenedL_continuousOn {m : ℕ}
    (X : Set (Allocation d)) (Λ : Set (Fin m → ℝ))
    (L : Allocation d → (Fin m → ℝ) → ℝ)
    (hL : ContinuousOn
      (fun p : Allocation d × (Fin m → ℝ) => L p.1 p.2)
      (X ×ˢ Λ)) :
    ContinuousOn
      (fun p : (Fin (TotalDim d) → ℝ) × (Fin m → ℝ) =>
        flattenedL d L p.1 p.2)
      (flattenedSet d X ×ˢ Λ) := by
  have hmap : ∀ p ∈ flattenedSet d X ×ˢ Λ,
      ((unflatten d p.1), p.2) ∈ X ×ˢ Λ := by
    rintro ⟨z, v⟩ ⟨⟨x, hx, rfl⟩, hv⟩
    simpa [unflatten_flatten] using (show (x, v) ∈ X ×ˢ Λ from ⟨hx, hv⟩)
  have hcont : Continuous
      (fun p : (Fin (TotalDim d) → ℝ) × (Fin m → ℝ) =>
        ((unflatten d p.1), p.2)) :=
    ((unflatten_continuous d).comp continuous_fst).prodMk continuous_snd
  simpa [flattenedL] using hL.comp hcont.continuousOn hmap

theorem restricted_gap_eq_flattened {m : ℕ}
    (X : Set (Allocation d)) (Λ : Set (Fin m → ℝ))
    (L : Allocation d → (Fin m → ℝ) → ℝ)
    (x : Allocation d) (lam : Fin m → ℝ) :
    IndirectMultipliers.SaddleJensen.restrictedGap X Λ L x lam =
      IndirectMultipliers.SaddleJensen.restrictedGap
        (flattenedSet d X) Λ (flattenedL d L) (flatten d x) lam := by
  have hsup :
      {r : ℝ | ∃ u ∈ X, r = L u lam} =
      {r : ℝ | ∃ z ∈ flattenedSet d X,
        r = flattenedL d L z lam} := by
    ext r
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨flatten d u, ⟨u, hu, rfl⟩,
        by simp [flattenedL, unflatten_flatten]⟩
    · rintro ⟨z, ⟨u, hu, rfl⟩, hr⟩
      exact ⟨u, hu, by simpa [flattenedL, unflatten_flatten] using hr⟩
  unfold IndirectMultipliers.SaddleJensen.restrictedGap
  rw [hsup]
  simp [flattenedL, unflatten_flatten]

end IndirectMultipliers.ProductFlatten
