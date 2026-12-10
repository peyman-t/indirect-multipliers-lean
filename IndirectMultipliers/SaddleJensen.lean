import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The finite-average Jensen bridge in the saddle-gap proof. -/

namespace IndirectMultipliers.SaddleJensen

variable {E F : Type*}
variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup F] [Module ℝ F]

noncomputable def average {T : ℕ} (x : Fin T → E) : E :=
  ∑ t : Fin T, (1 / (T : ℝ)) • x t

private theorem uniform_weights_sum (T : ℕ) (hT : 0 < T) :
    (∑ _t : Fin T, (1 / (T : ℝ))) = 1 := by
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hTne : (T : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hT)
  field_simp

/-- Concavity in the primal variable and convexity in the dual variable move
the saddle difference at the average below the average saddle difference. -/
theorem saddle_difference_average_le {T : ℕ} (hT : 0 < T)
    (X : Set E) (Λ : Set F) (L : E → F → ℝ)
    (x : Fin T → E) (lam : Fin T → F)
    (hx : ∀ t, x t ∈ X) (hlam : ∀ t, lam t ∈ Λ)
    (hconcave : ∀ v ∈ Λ, ConcaveOn ℝ X (fun y => L y v))
    (hconvex : ∀ u ∈ X, ConvexOn ℝ Λ (fun v => L u v))
    (u : E) (hu : u ∈ X) (v : F) (hv : v ∈ Λ) :
    L u (average lam) - L (average x) v ≤
      ∑ t : Fin T, (1 / (T : ℝ)) * (L u (lam t) - L (x t) v) := by
  have hweight : ∀ t ∈ (Finset.univ : Finset (Fin T)),
      0 ≤ (1 / (T : ℝ)) := by
    intro _ _
    exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hsum := uniform_weights_sum T hT
  have hconv := (hconvex u hu).map_sum_le hweight hsum (fun t _ => hlam t)
  have hconc := (hconcave v hv).le_map_sum hweight hsum (fun t _ => hx t)
  change L u (average lam) ≤
      ∑ t : Fin T, (1 / (T : ℝ)) • L u (lam t) at hconv
  change (∑ t : Fin T, (1 / (T : ℝ)) • L (x t) v) ≤
      L (average x) v at hconc
  simp only [smul_eq_mul] at hconv hconc
  calc
    L u (average lam) - L (average x) v ≤
        (∑ t : Fin T, (1 / (T : ℝ)) * L u (lam t)) -
          (∑ t : Fin T, (1 / (T : ℝ)) * L (x t) v) :=
      sub_le_sub hconv hconc
    _ = ∑ t : Fin T, (1 / (T : ℝ)) * (L u (lam t) - L (x t) v) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]

noncomputable def pairGap (X : Set E) (Λ : Set F) (L : E → F → ℝ)
    (xbar : E) (lambar : F) : ℝ :=
  sSup {r : ℝ | ∃ u ∈ X, ∃ v ∈ Λ, r = L u lambar - L xbar v}

noncomputable def linearizedPairSup {T : ℕ} (X : Set E) (Λ : Set F)
    (ell : Fin T → E → F → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ u ∈ X, ∃ v ∈ Λ,
    r = ∑ t : Fin T, (1 / (T : ℝ)) * ell t u v}

noncomputable def restrictedGap (X : Set E) (Λ : Set F) (L : E → F → ℝ)
    (xbar : E) (lambar : F) : ℝ :=
  sSup {r : ℝ | ∃ u ∈ X, r = L u lambar} -
    sInf {r : ℝ | ∃ v ∈ Λ, r = L xbar v}

/- The pairwise form of the gap equals max-minus-min when both extrema are
attained, as they are under the manuscript's compactness assumptions. -/
omit [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] in
theorem pair_gap_eq_restricted_gap_of_extrema
    (X : Set E) (Λ : Set F) (L : E → F → ℝ)
    (xbar : E) (lambar : F)
    (umax : E) (humax : umax ∈ X)
    (hmax : ∀ u ∈ X, L u lambar ≤ L umax lambar)
    (vmin : F) (hvmin : vmin ∈ Λ)
    (hmin : ∀ v ∈ Λ, L xbar vmin ≤ L xbar v) :
    pairGap X Λ L xbar lambar = restrictedGap X Λ L xbar lambar := by
  have hpair : pairGap X Λ L xbar lambar =
      L umax lambar - L xbar vmin := by
    unfold pairGap
    apply le_antisymm
    · apply csSup_le
      · exact ⟨_, ⟨umax, humax, vmin, hvmin, rfl⟩⟩
      · intro r hr
        rcases hr with ⟨u, hu, v, hv, rfl⟩
        exact sub_le_sub (hmax u hu) (hmin v hv)
    · apply le_csSup
      · refine ⟨L umax lambar - L xbar vmin, ?_⟩
        intro r hr
        rcases hr with ⟨u, hu, v, hv, rfl⟩
        exact sub_le_sub (hmax u hu) (hmin v hv)
      · exact ⟨umax, humax, vmin, hvmin, rfl⟩
  have hsup : sSup {r : ℝ | ∃ u ∈ X, r = L u lambar} =
      L umax lambar := by
    apply le_antisymm
    · apply csSup_le
      · exact ⟨_, ⟨umax, humax, rfl⟩⟩
      · intro r hr
        rcases hr with ⟨u, hu, rfl⟩
        exact hmax u hu
    · apply le_csSup
      · exact ⟨L umax lambar, fun r hr => by
          rcases hr with ⟨u, hu, rfl⟩
          exact hmax u hu⟩
      · exact ⟨umax, humax, rfl⟩
  have hinf : sInf {r : ℝ | ∃ v ∈ Λ, r = L xbar v} =
      L xbar vmin := by
    apply le_antisymm
    · apply csInf_le
      · exact ⟨L xbar vmin, fun r hr => by
          rcases hr with ⟨v, hv, rfl⟩
          exact hmin v hv⟩
      · exact ⟨vmin, hvmin, rfl⟩
    · apply le_csInf
      · exact ⟨_, ⟨vmin, hvmin, rfl⟩⟩
      · intro r hr
        rcases hr with ⟨v, hv, rfl⟩
        exact hmin v hv
  rw [hpair]
  simp [restrictedGap, hsup, hinf]

/-- Jensen and the per-iterate first-order inequality bound the actual
restricted saddle gap by the linearized comparator supremum. -/
theorem pair_gap_le_linearized_sup {T : ℕ} (hT : 0 < T)
    (X : Set E) (Λ : Set F) (L : E → F → ℝ)
    (x : Fin T → E) (lam : Fin T → F)
    (hx : ∀ t, x t ∈ X) (hlam : ∀ t, lam t ∈ Λ)
    (hX : X.Nonempty) (hΛ : Λ.Nonempty)
    (hconcave : ∀ v ∈ Λ, ConcaveOn ℝ X (fun y => L y v))
    (hconvex : ∀ u ∈ X, ConvexOn ℝ Λ (fun v => L u v))
    (ell : Fin T → E → F → ℝ)
    (hfirst : ∀ t u, u ∈ X → ∀ v, v ∈ Λ →
      L u (lam t) - L (x t) v ≤ ell t u v)
    (hbounded : BddAbove {r : ℝ | ∃ u ∈ X, ∃ v ∈ Λ,
      r = ∑ t : Fin T, (1 / (T : ℝ)) * ell t u v}) :
    pairGap X Λ L (average x) (average lam) ≤
      linearizedPairSup X Λ ell := by
  unfold pairGap linearizedPairSup
  apply csSup_le
  · rcases hX with ⟨u, hu⟩
    rcases hΛ with ⟨v, hv⟩
    exact ⟨_, ⟨u, hu, v, hv, rfl⟩⟩
  · intro r hr
    rcases hr with ⟨u, hu, v, hv, rfl⟩
    have hjensen := saddle_difference_average_le hT X Λ L x lam
      hx hlam hconcave hconvex u hu v hv
    have hweight : 0 ≤ 1 / (T : ℝ) :=
      div_nonneg (by norm_num) (Nat.cast_nonneg _)
    have hsum :
        (∑ t : Fin T, (1 / (T : ℝ)) *
          (L u (lam t) - L (x t) v)) ≤
          (∑ t : Fin T, (1 / (T : ℝ)) * ell t u v) := by
      apply Finset.sum_le_sum
      intro t _
      exact mul_le_mul_of_nonneg_left (hfirst t u hu v hv) hweight
    exact (hjensen.trans hsum).trans (le_csSup hbounded ⟨u, hu, v, hv, rfl⟩)

end IndirectMultipliers.SaddleJensen
