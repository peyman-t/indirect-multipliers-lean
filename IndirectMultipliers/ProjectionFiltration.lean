import IndirectMultipliers.AppendProjection
import IndirectMultipliers.MeasurableProjectedUpdate

namespace IndirectMultipliers.ProjectionFiltration

open MeasureTheory
open IndirectMultipliers.ProjectedRegret

private theorem sqDist_is_euclidean_distance_sq {d : ℕ}
    (a b : Fin d → ℝ) :
    sqDist a b =
      (dist ((EuclideanSpace.equiv (Fin d) ℝ).symm a)
        ((EuclideanSpace.equiv (Fin d) ℝ).symm b)) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt]
  · simp [sqDist, sqNorm, Real.dist_eq, sq_abs]
  · exact Finset.sum_nonneg (fun i hi => sq_nonneg _)

theorem continuous_of_sqDist_nonexpansive {d : ℕ}
    (P : (Fin d → ℝ) → Fin d → ℝ)
    (hne : ∀ a b, sqDist (P a) (P b) ≤ sqDist a b) :
    Continuous P := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
    EuclideanSpace.equiv (Fin d) ℝ
  have hdist (a b : Fin d → ℝ) :
      dist (e.symm (P a)) (e.symm (P b)) ≤
        dist (e.symm a) (e.symm b) := by
    have hs := hne a b
    rw [sqDist_is_euclidean_distance_sq,
      sqDist_is_euclidean_distance_sq] at hs
    change (dist (e.symm (P a)) (e.symm (P b))) ^ 2 ≤
      (dist (e.symm a) (e.symm b)) ^ 2 at hs
    nlinarith [show (0 : ℝ) ≤ dist (e.symm (P a)) (e.symm (P b)) from dist_nonneg,
      show (0 : ℝ) ≤ dist (e.symm a) (e.symm b) from dist_nonneg]
  have hQ : Continuous (fun u : EuclideanSpace ℝ (Fin d) =>
      e.symm (P (e u))) := by
    apply Metric.continuous_iff.mpr
    intro b ε hε
    refine ⟨ε, hε, ?_⟩
    intro a ha
    have h := hdist (e a) (e b)
    simpa using lt_of_le_of_lt h ha
  have hcomp : Continuous (fun a : Fin d → ℝ =>
      e ((fun u : EuclideanSpace ℝ (Fin d) => e.symm (P (e u)))
        (e.symm a))) :=
    e.continuous.comp (hQ.comp e.symm.continuous)
  simpa using hcomp

/-- The projection onto a compact convex primal-dual product can be chosen
continuous, in addition to meeting the exact regret-lemma geometry. -/
theorem exists_continuous_projection_for_appendSet {p q : ℕ}
    (X : Set (Fin p → ℝ)) (Λ : Set (Fin q → ℝ))
    (hXne : X.Nonempty) (hΛne : Λ.Nonempty)
    (hXcompact : IsCompact X) (hΛcompact : IsCompact Λ)
    (hXconvex : Convex ℝ X) (hΛconvex : Convex ℝ Λ) :
    ∃ P : (Fin (p + q) → ℝ) → (Fin (p + q) → ℝ),
      (∀ a, P a ∈ AppendProjection.appendSet X Λ) ∧
      (∀ a u, u ∈ AppendProjection.appendSet X Λ →
        dot (fun i => a i - P a i) (fun i => u i - P a i) ≤ 0) ∧
      (∀ a b, sqDist (P a) (P b) ≤ sqDist a b) ∧
      (∀ u ∈ AppendProjection.appendSet X Λ, P u = u) ∧
      Continuous P := by
  obtain ⟨P, hmem, hvar, hne, hfix⟩ :=
    AppendProjection.exists_projection_for_appendSet X Λ hXne hΛne
      hXcompact hΛcompact hXconvex hΛconvex
  exact ⟨P, hmem, hvar, hne, hfix,
    continuous_of_sqDist_nonexpansive P hne⟩

/-- If the fresh oracle is observable at the next filtration level, the
projected recursion is adapted. This derives the predictable coordinate
premise used in the stochastic gap theorem. -/
theorem adapted_projected_recursion
    {Ω : Type*} {d : ℕ}
    (m : ℕ → MeasurableSpace Ω) (hmmono : Monotone m)
    (P : (Fin d → ℝ) → Fin d → ℝ)
    (hne : ∀ a b, sqDist (P a) (P b) ≤ sqDist a b)
    (η : ℝ) (z₀ : Fin d → ℝ)
    (z Fhat : ℕ → Ω → Fin d → ℝ)
    (hz₀ : ∀ ω, z 0 ω = z₀)
    (hFhat : ∀ t, Measurable[m (t + 1)] (Fhat t))
    (hupdate : ∀ ω t,
      z (t + 1) ω = P (fun i => z t ω i - η * Fhat t ω i)) :
    (∀ t, Measurable[m t] (z t)) ∧
      (∀ t i, StronglyMeasurable[m t]
        (fun ω => z t ω i - z₀ i)) := by
  have hP := continuous_of_sqDist_nonexpansive P hne
  have hz : ∀ t, Measurable[m t] (z t) := by
    intro t
    induction t with
    | zero =>
        have heq : z 0 = fun _ => z₀ := funext hz₀
        rw [heq]
        exact measurable_const
    | succ t ih =>
        letI : MeasurableSpace Ω := m (t + 1)
        have ih' : Measurable[m (t + 1)] (z t) :=
          ih.mono (hmmono (Nat.le_succ t)) le_rfl
        have hstep := MeasurableProjectedUpdate.measurable_projected_step
          (z t) (Fhat t) P ih' (hFhat t) hP η
        have heq : z (t + 1) =
            (fun ω => P (fun i => z t ω i - η * Fhat t ω i)) :=
          funext (fun ω => hupdate ω t)
        rw [heq]
        exact hstep
  refine ⟨hz, ?_⟩
  intro t i
  letI : MeasurableSpace Ω := m t
  exact (((measurable_pi_iff.mp (hz t)) i).sub measurable_const).stronglyMeasurable

/-- Fresh process noise, observable after its round, is measurable at each
later history level. -/
theorem past_noise_is_adapted
    {Ω : Type*} {d : ℕ}
    (m : ℕ → MeasurableSpace Ω) (hmmono : Monotone m)
    (ξ : ℕ → Ω → Fin d → ℝ)
    (hξ : ∀ s, Measurable[m (s + 1)] (ξ s)) :
    ∀ s t i, s < t → StronglyMeasurable[m t]
      (fun ω => ξ s ω i) := by
  intro s t i hst
  have hs : Measurable[m t] (ξ s) :=
    (hξ s).mono (hmmono (Nat.succ_le_iff.mpr hst)) le_rfl
  letI : MeasurableSpace Ω := m t
  exact ((measurable_pi_iff.mp hs) i).stronglyMeasurable

end IndirectMultipliers.ProjectionFiltration
