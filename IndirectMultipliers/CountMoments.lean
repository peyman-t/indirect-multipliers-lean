import Mathlib.Probability.Distributions.Poisson
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Series moments for the Poisson count channel. -/

namespace IndirectMultipliers.CountMoments

open scoped NNReal
open ProbabilityTheory

theorem poisson_shift (r : ℝ≥0) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * poissonPMFReal r (n + 1) =
      (r : ℝ) * poissonPMFReal r n := by
  unfold poissonPMFReal
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem poisson_mean_summable (r : ℝ≥0) :
    Summable (fun n : ℕ => (n : ℝ) * poissonPMFReal r n) := by
  apply (summable_nat_add_iff 1).mp
  have hfun : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) *
      poissonPMFReal r (n + 1)) =
      (fun n => (r : ℝ) * poissonPMFReal r n) := by
    funext n
    exact poisson_shift r n
  rw [hfun]
  exact Summable.mul_left (r : ℝ) (poissonPMFRealSum r).summable

theorem poisson_mean (r : ℝ≥0) :
    (∑' n : ℕ, (n : ℝ) * poissonPMFReal r n) = (r : ℝ) := by
  let f : ℕ → ℝ := fun n => (n : ℝ) * poissonPMFReal r n
  have hshiftFun : (fun n : ℕ => f (n + 1)) =
      (fun n => (r : ℝ) * poissonPMFReal r n) := by
    funext n
    exact poisson_shift r n
  have hshift : Summable (fun n : ℕ => f (n + 1)) := by
    rw [hshiftFun]
    exact Summable.mul_left (r : ℝ) (poissonPMFRealSum r).summable
  have hfull : Summable f := (summable_nat_add_iff 1).mp hshift
  have hsplit := hfull.tsum_eq_zero_add
  rw [hshiftFun] at hsplit
  have hscaled := (HasSum.mul_left (r : ℝ) (poissonPMFRealSum r)).tsum_eq
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, zero_add] at hsplit
  simpa [f] using hsplit.trans hscaled

private theorem poisson_second_shift (r : ℝ≥0) (n : ℕ) :
    ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
        poissonPMFReal r (n + 2) =
      (r : ℝ) ^ 2 * poissonPMFReal r n := by
  calc
    ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
        poissonPMFReal r (n + 2) =
      ((n + 1 : ℕ) : ℝ) *
        (((n + 2 : ℕ) : ℝ) * poissonPMFReal r (n + 2)) := by ring
    _ = ((n + 1 : ℕ) : ℝ) *
        ((r : ℝ) * poissonPMFReal r (n + 1)) := by
      rw [show n + 2 = (n + 1) + 1 by omega, poisson_shift]
    _ = (r : ℝ) *
        (((n + 1 : ℕ) : ℝ) * poissonPMFReal r (n + 1)) := by ring
    _ = (r : ℝ) * ((r : ℝ) * poissonPMFReal r n) := by
      rw [poisson_shift]
    _ = (r : ℝ) ^ 2 * poissonPMFReal r n := by ring

theorem poisson_second_factorial_summable (r : ℝ≥0) :
    Summable (fun n : ℕ => (n : ℝ) * ((n - 1 : ℕ) : ℝ) *
      poissonPMFReal r n) := by
  apply (summable_nat_add_iff 2).mp
  have hfun : (fun n : ℕ => ((n + 2 : ℕ) : ℝ) *
      (((n + 2 - 1 : ℕ) : ℝ)) * poissonPMFReal r (n + 2)) =
      (fun n => (r : ℝ) ^ 2 * poissonPMFReal r n) := by
    funext n
    simpa using poisson_second_shift r n
  rw [hfun]
  exact Summable.mul_left ((r : ℝ) ^ 2) (poissonPMFRealSum r).summable

private theorem nat_square_decomp (n : ℕ) :
    (n : ℝ) ^ 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) + (n : ℝ) := by
  cases n with
  | zero => norm_num
  | succ k =>
      simp only [Nat.succ_sub_one]
      push_cast
      ring

theorem poisson_second_factorial_moment (r : ℝ≥0) :
    (∑' n : ℕ, (n : ℝ) * ((n - 1 : ℕ) : ℝ) *
      poissonPMFReal r n) = (r : ℝ) ^ 2 := by
  let f : ℕ → ℝ := fun n =>
    (n : ℝ) * ((n - 1 : ℕ) : ℝ) * poissonPMFReal r n
  have hshiftFun : (fun n : ℕ => f (n + 2)) =
      (fun n => (r : ℝ) ^ 2 * poissonPMFReal r n) := by
    funext n
    simpa [f, Nat.add_sub_cancel_left] using poisson_second_shift r n
  have hshift : Summable (fun n : ℕ => f (n + 2)) := by
    rw [hshiftFun]
    exact Summable.mul_left ((r : ℝ) ^ 2) (poissonPMFRealSum r).summable
  have hfull : Summable f := (summable_nat_add_iff 2).mp hshift
  have hfirst : Summable (fun n : ℕ => f (n + 1)) :=
    (summable_nat_add_iff 1).mpr hfull
  have hsplit1 := hfull.tsum_eq_zero_add
  have hsplit2 := hfirst.tsum_eq_zero_add
  rw [hshiftFun] at hsplit2
  have hscaled := (HasSum.mul_left ((r : ℝ) ^ 2) (poissonPMFRealSum r)).tsum_eq
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 0 := by simp [f]
  rw [hf0, zero_add] at hsplit1
  rw [hf1, zero_add] at hsplit2
  exact (by simpa [f] using hsplit1.trans (hsplit2.trans hscaled))

theorem poisson_second_raw_moment (r : ℝ≥0) :
    (∑' n : ℕ, (n : ℝ) ^ 2 * poissonPMFReal r n) =
      (r : ℝ) ^ 2 + (r : ℝ) := by
  have hterm (n : ℕ) :
      (n : ℝ) ^ 2 * poissonPMFReal r n =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * poissonPMFReal r n +
          (n : ℝ) * poissonPMFReal r n := by
    rw [nat_square_decomp]
    ring
  simp_rw [hterm]
  rw [Summable.tsum_add (poisson_second_factorial_summable r)
    (poisson_mean_summable r)]
  rw [poisson_second_factorial_moment, poisson_mean]

end IndirectMultipliers.CountMoments
