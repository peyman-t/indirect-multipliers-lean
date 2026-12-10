import IndirectMultipliers.ConvexProjection
import IndirectMultipliers.LinearizedSupMeasurability
import Mathlib.Topology.Homeomorph.Lemmas

/-! Compact convex geometry of the concatenated primal-dual comparator set. -/

namespace IndirectMultipliers.AppendProjection

open IndirectMultipliers.ProjectedRegret

def appendSet {p q : ℕ}
    (X : Set (Fin p → ℝ)) (Λ : Set (Fin q → ℝ)) :
    Set (Fin (p + q) → ℝ) :=
  {w | ∃ u ∈ X, ∃ v ∈ Λ, w = Fin.append u v}

theorem appendSet_nonempty {p q : ℕ}
    (X : Set (Fin p → ℝ)) (Λ : Set (Fin q → ℝ))
    (hX : X.Nonempty) (hΛ : Λ.Nonempty) :
    (appendSet X Λ).Nonempty := by
  rcases hX with ⟨u, hu⟩
  rcases hΛ with ⟨v, hv⟩
  exact ⟨Fin.append u v, u, hu, v, hv, rfl⟩

theorem appendSet_compact {p q : ℕ}
    (X : Set (Fin p → ℝ)) (Λ : Set (Fin q → ℝ))
    (hX : IsCompact X) (hΛ : IsCompact Λ) :
    IsCompact (appendSet X Λ) := by
  exact IndirectMultipliers.LinearizedSupMeasurability.encoded_comparator_compact
    X Λ hX hΛ Fin.append (Fin.continuous_append p q)
    (appendSet X Λ) rfl

theorem appendSet_convex {p q : ℕ}
    (X : Set (Fin p → ℝ)) (Λ : Set (Fin q → ℝ))
    (hX : Convex ℝ X) (hΛ : Convex ℝ Λ) :
    Convex ℝ (appendSet X Λ) := by
  rintro w ⟨u, hu, v, hv, rfl⟩ w' ⟨u', hu', v', hv', rfl⟩
    a b ha hb hab
  refine ⟨a • u + b • u', hX hu hu' ha hb hab,
    a • v + b • v', hΛ hv hv' ha hb hab, ?_⟩
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Fin.append_left, Pi.add_apply, Pi.smul_apply]
  · simp [Fin.append_right, Pi.add_apply, Pi.smul_apply]

theorem exists_projection_for_appendSet {p q : ℕ}
    (X : Set (Fin p → ℝ)) (Λ : Set (Fin q → ℝ))
    (hXne : X.Nonempty) (hΛne : Λ.Nonempty)
    (hXcompact : IsCompact X) (hΛcompact : IsCompact Λ)
    (hXconvex : Convex ℝ X) (hΛconvex : Convex ℝ Λ) :
    ∃ P : (Fin (p + q) → ℝ) → (Fin (p + q) → ℝ),
      (∀ a, P a ∈ appendSet X Λ) ∧
      (∀ a u, u ∈ appendSet X Λ →
        dot (fun i => a i - P a i) (fun i => u i - P a i) ≤ 0) ∧
      (∀ a c, sqDist (P a) (P c) ≤ sqDist a c) ∧
      (∀ u ∈ appendSet X Λ, P u = u) :=
  IndirectMultipliers.ConvexProjection.exists_projection_for_projected_regret
    (appendSet X Λ) (appendSet_nonempty X Λ hXne hΛne)
    (appendSet_compact X Λ hXcompact hΛcompact)
    (appendSet_convex X Λ hXconvex hΛconvex)

end IndirectMultipliers.AppendProjection
