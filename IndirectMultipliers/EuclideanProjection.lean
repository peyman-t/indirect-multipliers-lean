import IndirectMultipliers.ProjectedRegret
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite-coordinate consequences of Euclidean projection optimality. -/

namespace IndirectMultipliers.EuclideanProjection

open IndirectMultipliers.ProjectedRegret

/-- The standard variational characterization of projection onto a convex set
implies both nonexpansiveness and fixed points in squared Euclidean distance. -/
theorem variational_projection_nonexpansive_and_fixed
    {d : ℕ} (Z : Set (Fin d → ℝ))
    (P : (Fin d → ℝ) → Fin d → ℝ)
    (hmem : ∀ a, P a ∈ Z)
    (hvariational : ∀ a u, u ∈ Z →
      dot (fun i => a i - P a i) (fun i => u i - P a i) ≤ 0) :
    (∀ a b, sqDist (P a) (P b) ≤ sqDist a b) ∧
      (∀ u ∈ Z, P u = u) := by
  constructor
  · intro a b
    let p := P a
    let q := P b
    let c : Fin d → ℝ := fun i => (a i - p i) - (b i - q i)
    let e : Fin d → ℝ := fun i => p i - q i
    have hfirst := hvariational a q (hmem b)
    have hsecond := hvariational b p (hmem a)
    have hcross : 0 ≤ dot c e := by
      have heq : dot c e =
          -dot (fun i => a i - p i) (fun i => q i - p i) -
            dot (fun i => b i - q i) (fun i => p i - q i) := by
        unfold dot c e
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [heq]
      change dot (fun i => a i - P a i)
        (fun i => P b i - P a i) ≤ 0 at hfirst
      change dot (fun i => b i - P b i)
        (fun i => P a i - P b i) ≤ 0 at hsecond
      linarith
    have hexpand : sqDist a b = sqDist p q + sqNorm c + 2 * dot c e := by
      unfold sqDist sqNorm dot c e
      calc
        (∑ i : Fin d, (a i - b i) ^ 2) =
            ∑ i : Fin d,
              ((p i - q i) ^ 2 +
                ((a i - p i) - (b i - q i)) ^ 2 +
                2 * (((a i - p i) - (b i - q i)) * (p i - q i))) := by
                  apply Finset.sum_congr rfl
                  intro i _
                  ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [sqNorm_nonneg c]
  · intro u hu
    have hvar := hvariational u u hu
    have hdot : dot (fun i => u i - P u i) (fun i => u i - P u i) =
        sqDist u (P u) := by
      unfold dot sqDist sqNorm
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hdot] at hvar
    have hzero : sqDist u (P u) = 0 :=
      le_antisymm hvar (sqDist_nonneg u (P u))
    funext i
    have hsingle : (u i - P u i) ^ 2 ≤ sqDist u (P u) := by
      unfold sqDist sqNorm
      exact Finset.single_le_sum
        (fun j _ => sq_nonneg (u j - P u j)) (Finset.mem_univ i)
    rw [hzero] at hsingle
    nlinarith [sq_nonneg (u i - P u i)]

def boxProject {d : ℕ} (B : ℝ) (a : Fin d → ℝ) : Fin d → ℝ :=
  fun i => max 0 (min (a i) B)

theorem boxProject_mem {d : ℕ} (B : ℝ) (hB : 0 ≤ B)
    (a : Fin d → ℝ) :
    ∀ i, 0 ≤ boxProject B a i ∧ boxProject B a i ≤ B := by
  intro i
  constructor
  · exact le_max_left _ _
  · exact max_le hB (min_le_right _ _)

theorem boxProject_fixed {d : ℕ} (B : ℝ)
    (u : Fin d → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ B) :
    boxProject B u = u := by
  funext i
  simp [boxProject, min_eq_left (hu i).2, max_eq_right (hu i).1]

theorem boxProject_nonexpansive {d : ℕ} (B : ℝ)
    (a b : Fin d → ℝ) :
    sqDist (boxProject B a) (boxProject B b) ≤ sqDist a b := by
  unfold sqDist sqNorm
  apply Finset.sum_le_sum
  intro i _
  have hmin : |min (a i) B - min (b i) B| ≤ |a i - b i| := by
    simpa using (abs_min_sub_min_le_max (a i) B (b i) B)
  have hmax : |boxProject B a i - boxProject B b i| ≤
      |min (a i) B - min (b i) B| := by
    simpa [boxProject, max_comm] using
      (abs_max_sub_max_le_abs (min (a i) B) (min (b i) B) 0)
  have h := hmax.trans hmin
  have hprod : 0 ≤
      (|a i - b i| - |boxProject B a i - boxProject B b i|) *
      (|a i - b i| + |boxProject B a i - boxProject B b i|) :=
    mul_nonneg (sub_nonneg.mpr h)
      (add_nonneg (abs_nonneg _) (abs_nonneg _))
  change (boxProject B a i - boxProject B b i) ^ 2 ≤
    (a i - b i) ^ 2
  nlinarith [sq_abs (boxProject B a i - boxProject B b i),
    sq_abs (a i - b i), abs_nonneg (boxProject B a i - boxProject B b i),
    abs_nonneg (a i - b i), hprod]

end IndirectMultipliers.EuclideanProjection
