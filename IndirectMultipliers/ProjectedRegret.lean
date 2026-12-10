import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The deterministic projected-gradient inequality used in the manuscript's
finite-time saddle-gap proof. The projection is represented by its
nonexpansiveness and fixed-point properties. The martingale and Jensen steps
of the expected saddle-gap theorem are not in this file.
-/

namespace IndirectMultipliers.ProjectedRegret

open scoped BigOperators

def sqNorm {d : ℕ} (a : Fin d → ℝ) : ℝ := ∑ i, (a i) ^ 2

def sqDist {d : ℕ} (a b : Fin d → ℝ) : ℝ :=
  sqNorm (fun i => a i - b i)

def dot {d : ℕ} (a b : Fin d → ℝ) : ℝ := ∑ i, a i * b i

theorem sqNorm_nonneg {d : ℕ} (a : Fin d → ℝ) : 0 ≤ sqNorm a := by
  unfold sqNorm
  apply Finset.sum_nonneg
  intro i _
  exact sq_nonneg _

theorem sqDist_nonneg {d : ℕ} (a b : Fin d → ℝ) : 0 ≤ sqDist a b :=
  sqNorm_nonneg _

theorem sqDist_step_expand {d : ℕ} (z F u : Fin d → ℝ) (eta : ℝ) :
    sqDist (fun i => z i - eta * F i) u =
      sqDist z u - 2 * eta * dot F (fun i => z i - u i) +
        eta ^ 2 * sqNorm F := by
  unfold sqDist sqNorm dot
  calc
    (∑ i, (z i - eta * F i - u i) ^ 2) =
        ∑ i, ((z i - u i) ^ 2 - 2 * eta * (F i * (z i - u i)) +
          eta ^ 2 * (F i) ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
    _ = (∑ i, (z i - u i) ^ 2) -
        2 * eta * (∑ i, F i * (z i - u i)) +
          eta ^ 2 * (∑ i, (F i) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            simp only [Finset.mul_sum]

theorem projected_one_step {d : ℕ}
    (P : (Fin d → ℝ) → (Fin d → ℝ))
    (z znext F u : Fin d → ℝ) (eta : ℝ)
    (hne : ∀ a b, sqDist (P a) (P b) ≤ sqDist a b)
    (hupdate : znext = P (fun i => z i - eta * F i))
    (hfix : P u = u) :
    2 * eta * dot F (fun i => z i - u i) ≤
      sqDist z u - sqDist znext u + eta ^ 2 * sqNorm F := by
  have hproj := hne (fun i => z i - eta * F i) u
  rw [← hupdate, hfix] at hproj
  rw [sqDist_step_expand] at hproj
  linarith

theorem telescoping_distance (a : ℕ → ℝ) (T : ℕ) :
    (∑ t ∈ Finset.range T, (a t - a (t + 1))) = a 0 - a T := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      ring

theorem projected_cumulative_regret {d : ℕ}
    (P : (Fin d → ℝ) → (Fin d → ℝ))
    (z F : ℕ → Fin d → ℝ) (u : Fin d → ℝ)
    (eta : ℝ) (T : ℕ)
    (hne : ∀ a b, sqDist (P a) (P b) ≤ sqDist a b)
    (hupdate : ∀ t, z (t + 1) = P (fun i => z t i - eta * F t i))
    (hfix : P u = u) :
    2 * eta * (∑ t ∈ Finset.range T,
      dot (F t) (fun i => z t i - u i)) ≤
      sqDist (z 0) u + eta ^ 2 *
        (∑ t ∈ Finset.range T, sqNorm (F t)) := by
  have hsum :
      (∑ t ∈ Finset.range T,
        2 * eta * dot (F t) (fun i => z t i - u i)) ≤
      ∑ t ∈ Finset.range T,
        (sqDist (z t) u - sqDist (z (t + 1)) u + eta ^ 2 * sqNorm (F t)) := by
    apply Finset.sum_le_sum
    intro t _
    exact projected_one_step P (z t) (z (t + 1)) (F t) u eta
      hne (hupdate t) hfix
  have htel := telescoping_distance (fun t => sqDist (z t) u) T
  have hsum' :
      2 * eta * (∑ t ∈ Finset.range T,
        dot (F t) (fun i => z t i - u i)) ≤
      sqDist (z 0) u - sqDist (z T) u + eta ^ 2 *
        (∑ t ∈ Finset.range T, sqNorm (F t)) := by
    rw [Finset.sum_add_distrib, htel] at hsum
    simpa only [Finset.mul_sum] using hsum
  linarith [sqDist_nonneg (z T) u]

theorem projected_regret_bound {d : ℕ}
    (P : (Fin d → ℝ) → (Fin d → ℝ))
    (z F : ℕ → Fin d → ℝ) (u : Fin d → ℝ)
    (eta D : ℝ) (T : ℕ) (heta : 0 < eta)
    (hne : ∀ a b, sqDist (P a) (P b) ≤ sqDist a b)
    (hupdate : ∀ t, z (t + 1) = P (fun i => z t i - eta * F t i))
    (hfix : P u = u)
    (hdiam : sqDist (z 0) u ≤ D ^ 2) :
    (∑ t ∈ Finset.range T,
      dot (F t) (fun i => z t i - u i)) ≤
      (D ^ 2 + eta ^ 2 *
        (∑ t ∈ Finset.range T, sqNorm (F t))) / (2 * eta) := by
  have hregret := projected_cumulative_regret P z F u eta T hne hupdate hfix
  apply (le_div_iff₀ (by positivity : 0 < 2 * eta)).2
  nlinarith

end IndirectMultipliers.ProjectedRegret
