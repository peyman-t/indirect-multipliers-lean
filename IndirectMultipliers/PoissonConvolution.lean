import Mathlib.Probability.Distributions.Poisson
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The finite coefficient identity behind superposition of independent Poisson counts. -/

namespace IndirectMultipliers.PoissonConvolution

open scoped BigOperators NNReal
open ProbabilityTheory

theorem exp_generating_convolution (a b : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (a ^ k / (k.factorial : ℝ)) *
        (b ^ (n - k) / ((n - k).factorial : ℝ))) =
      (a + b) ^ n / (n.factorial : ℝ) := by
  have hterm (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      (a ^ k / (k.factorial : ℝ)) *
          (b ^ (n - k) / ((n - k).factorial : ℝ)) =
        (a ^ k * b ^ (n - k) * (n.choose k : ℝ)) /
          (n.factorial : ℝ) := by
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hf : (n.choose k : ℝ) * (k.factorial : ℝ) *
        ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
    have hfk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hfnk : ((n - k).factorial : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (n - k)
    have hfn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
    rw [← hf]
    ring
  calc
    (∑ k ∈ Finset.range (n + 1),
        (a ^ k / (k.factorial : ℝ)) *
          (b ^ (n - k) / ((n - k).factorial : ℝ))) =
      ∑ k ∈ Finset.range (n + 1),
        (a ^ k * b ^ (n - k) * (n.choose k : ℝ)) /
          (n.factorial : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hterm k hk
    _ = (a + b) ^ n / (n.factorial : ℝ) := by
      rw [add_pow, Finset.sum_div]

theorem poisson_pmf_convolution (r s : ℝ≥0) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      poissonPMFReal r k * poissonPMFReal s (n - k)) =
      poissonPMFReal (r + s) n := by
  have hcast : ((r + s : ℝ≥0) : ℝ) = (r : ℝ) + (s : ℝ) := by norm_num
  have hexp : Real.exp (-(r : ℝ)) * Real.exp (-(s : ℝ)) =
      Real.exp (-((r + s : ℝ≥0) : ℝ)) := by
    rw [← Real.exp_add, hcast]
    congr 1
    ring
  calc
    (∑ k ∈ Finset.range (n + 1),
        poissonPMFReal r k * poissonPMFReal s (n - k)) =
      ∑ k ∈ Finset.range (n + 1),
        (Real.exp (-(r : ℝ)) * Real.exp (-(s : ℝ))) *
          (((r : ℝ) ^ k / (k.factorial : ℝ)) *
            ((s : ℝ) ^ (n - k) / ((n - k).factorial : ℝ))) := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [poissonPMFReal]
      ring
    _ = (Real.exp (-(r : ℝ)) * Real.exp (-(s : ℝ))) *
        (∑ k ∈ Finset.range (n + 1),
          ((r : ℝ) ^ k / (k.factorial : ℝ)) *
            ((s : ℝ) ^ (n - k) / ((n - k).factorial : ℝ))) := by
      rw [Finset.mul_sum]
    _ = poissonPMFReal (r + s) n := by
      rw [exp_generating_convolution, hexp]
      simp [poissonPMFReal, hcast]
      ring

def coefficientConvolution (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), f k * g (n - k)

theorem poisson_coefficient_convolution (r s : ℝ≥0) :
    coefficientConvolution (poissonPMFReal r) (poissonPMFReal s) =
      poissonPMFReal (r + s) := by
  funext n
  exact poisson_pmf_convolution r s n

noncomputable def poissonConvolutionList : List ℝ≥0 → (ℕ → ℝ)
  | [] => fun n => if n = 0 then 1 else 0
  | r :: rs => coefficientConvolution (poissonPMFReal r) (poissonConvolutionList rs)

theorem poisson_zero_rate (n : ℕ) :
    poissonPMFReal 0 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [poissonPMFReal]
  | succ n => simp [poissonPMFReal]

theorem poisson_list_convolution (rates : List ℝ≥0) :
    poissonConvolutionList rates = poissonPMFReal rates.sum := by
  induction rates with
  | nil =>
      funext n
      simpa [poissonConvolutionList] using (poisson_zero_rate n).symm
  | cons r rs ih =>
      simp only [poissonConvolutionList, List.sum_cons]
      rw [ih]
      exact poisson_coefficient_convolution r rs.sum

end IndirectMultipliers.PoissonConvolution
