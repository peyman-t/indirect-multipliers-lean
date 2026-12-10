import IndirectMultipliers.CountBias
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The factorial-moment tail estimate for the saturated Poisson channel. -/

namespace IndirectMultipliers.CountTail

open scoped NNReal
open ProbabilityTheory
open IndirectMultipliers.CountBias

private theorem choose_pmf_shift (r : ℝ≥0) (n L : ℕ) :
    ((n + 1).choose (L + 1) : ℝ) * poissonPMFReal r (n + 1) =
      (r : ℝ) / (L + 1) * ((n.choose L : ℝ) * poissonPMFReal r n) := by
  have hc : ((n + 1).choose (L + 1) : ℝ) * (L + 1 : ℝ) =
      (n + 1 : ℝ) * (n.choose L : ℝ) := by
    exact_mod_cast (Nat.succ_mul_choose_eq n L).symm
  have hp : (n + 1 : ℝ) * poissonPMFReal r (n + 1) =
      (r : ℝ) * poissonPMFReal r n := by
    simpa only [Nat.cast_add, Nat.cast_one] using CountMoments.poisson_shift r n
  have hL : (L + 1 : ℝ) ≠ 0 := by positivity
  apply (mul_right_cancel₀ hL)
  calc
    (((n + 1).choose (L + 1) : ℝ) * poissonPMFReal r (n + 1)) * (L + 1 : ℝ)
        = (((n + 1).choose (L + 1) : ℝ) * (L + 1 : ℝ)) *
            poissonPMFReal r (n + 1) := by ring
    _ = ((n + 1 : ℝ) * (n.choose L : ℝ)) * poissonPMFReal r (n + 1) := by rw [hc]
    _ = (n.choose L : ℝ) * ((n + 1 : ℝ) * poissonPMFReal r (n + 1)) := by ring
    _ = (n.choose L : ℝ) * ((r : ℝ) * poissonPMFReal r n) := by rw [hp]
    _ = ((r : ℝ) / (L + 1) * ((n.choose L : ℝ) * poissonPMFReal r n)) *
          (L + 1 : ℝ) := by field_simp; ring

private theorem choose_moment (r : ℝ≥0) (L : ℕ) :
    Summable (fun n : ℕ => (n.choose L : ℝ) * poissonPMFReal r n) ∧
      (∑' n : ℕ, (n.choose L : ℝ) * poissonPMFReal r n) =
        (r : ℝ) ^ L / (L.factorial : ℝ) := by
  induction L with
  | zero =>
      constructor
      · simpa using (poissonPMFRealSum r).summable
      · simpa using (poissonPMFRealSum r).tsum_eq
  | succ L ih =>
      let f : ℕ → ℝ := fun n => (n.choose (L + 1) : ℝ) * poissonPMFReal r n
      have hshift : (fun n => f (n + 1)) =
          (fun n => (r : ℝ) / (L + 1) * ((n.choose L : ℝ) * poissonPMFReal r n)) := by
        funext n
        exact choose_pmf_shift r n L
      have hs : Summable (fun n => f (n + 1)) := by
        rw [hshift]
        exact Summable.mul_left _ ih.1
      have hf : Summable f := (summable_nat_add_iff 1).mp hs
      have hzero : f 0 = 0 := by simp [f]
      have hsum := hf.tsum_eq_zero_add
      rw [hzero, zero_add, hshift] at hsum
      have hscaled := (HasSum.mul_left ((r : ℝ) / (L + 1)) ih.1.hasSum).tsum_eq
      constructor
      · exact hf
      · change (∑' n, f n) = _
        rw [hsum, hscaled, ih.2]
        rw [pow_succ, Nat.factorial_succ]
        push_cast
        field_simp
        ring

theorem poisson_tail_factorial_bound (r : ℝ≥0) (L : ℕ) :
    tailProbability r L ≤ (r : ℝ) ^ L / (L.factorial : ℝ) := by
  have ht : Summable (fun n : ℕ => if L ≤ n then poissonPMFReal r n else 0) := by
    apply Summable.of_nonneg_of_le
    · intro n
      split_ifs <;> first | exact poissonPMFReal_nonneg | exact le_rfl
    · intro n
      split_ifs <;> first | exact le_rfl | exact poissonPMFReal_nonneg
    · exact (poissonPMFRealSum r).summable
  have hterm (n : ℕ) :
      (if L ≤ n then poissonPMFReal r n else 0) ≤
        (n.choose L : ℝ) * poissonPMFReal r n := by
    by_cases h : L ≤ n
    · simp only [if_pos h]
      have hc : (1 : ℝ) ≤ (n.choose L : ℝ) := by
        exact_mod_cast (Nat.succ_le_iff.mpr (Nat.choose_pos h))
      simpa using mul_le_mul_of_nonneg_right hc poissonPMFReal_nonneg
    · simp only [if_neg h]
      exact mul_nonneg (Nat.cast_nonneg _) poissonPMFReal_nonneg
  have hle := ht.tsum_le_tsum hterm (choose_moment r L).1
  simpa [tailProbability, (choose_moment r L).2] using hle

/-- The complete unscaled clipping-bias envelope, uniformly over rates `r ≤ R`. -/
theorem expected_clipping_loss_bound (r R : ℝ≥0) (L : ℕ) (hr : r ≤ R) :
    0 ≤ (r : ℝ) - expectedClipped r L ∧
      (r : ℝ) - expectedClipped r L ≤
        (R : ℝ) * min 1 ((R : ℝ) ^ L / (L.factorial : ℝ)) := by
  have hnonneg : 0 ≤ expectedExcess r L := by
    unfold expectedExcess
    apply tsum_nonneg
    intro n
    exact mul_nonneg (Nat.cast_nonneg _) poissonPMFReal_nonneg
  have hpow : (r : ℝ) ^ L ≤ (R : ℝ) ^ L := by
    apply pow_le_pow_left₀ (by exact_mod_cast r.property)
    · exact_mod_cast hr
  have htail : tailProbability r L ≤
      min 1 ((R : ℝ) ^ L / (L.factorial : ℝ)) := by
    apply le_min
    · exact tail_probability_le_one r L
    · exact (poisson_tail_factorial_bound r L).trans
        (div_le_div_of_nonneg_right hpow (by positivity))
  have hr' : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr
  have hR : 0 ≤ (R : ℝ) := by exact_mod_cast R.property
  have hmin : 0 ≤ min 1 ((R : ℝ) ^ L / (L.factorial : ℝ)) := by
    exact le_min (by norm_num) (div_nonneg (pow_nonneg hR _) (by positivity))
  rw [expected_excess_identity]
  constructor
  · exact hnonneg
  · calc
      expectedExcess r L ≤ (r : ℝ) * tailProbability r L :=
        expected_excess_le_rate_tail r L
      _ ≤ (r : ℝ) * min 1 ((R : ℝ) ^ L / (L.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left htail (by exact_mod_cast r.property)
      _ ≤ (R : ℝ) * min 1 ((R : ℝ) ^ L / (L.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hr' hmin

/-- Equation (countbias) for the estimator `min(L,C)/β`. -/
theorem saturated_price_bias_bound (β q Q : ℝ) (L : ℕ)
    (hβ : 0 < β) (hq : 0 ≤ q) (hqQ : q ≤ Q) :
    let r : ℝ≥0 := ⟨β * q, mul_nonneg hβ.le hq⟩
    0 ≤ q - expectedClipped r L / β ∧
      q - expectedClipped r L / β ≤
        Q * min 1 ((β * Q) ^ L / (L.factorial : ℝ)) := by
  let r : ℝ≥0 := ⟨β * q, mul_nonneg hβ.le hq⟩
  let R : ℝ≥0 := ⟨β * Q, mul_nonneg hβ.le (hq.trans hqQ)⟩
  have hr : r ≤ R := by
    change β * q ≤ β * Q
    exact mul_le_mul_of_nonneg_left hqQ hβ.le
  have h := expected_clipping_loss_bound r R L hr
  have hrewrite :
      q - expectedClipped r L / β =
        ((r : ℝ) - expectedClipped r L) / β := by
    change q - expectedClipped r L / β =
      (β * q - expectedClipped r L) / β
    field_simp
    ring
  dsimp only
  rw [hrewrite]
  constructor
  · exact div_nonneg h.1 hβ.le
  · have hdiv := div_le_div_of_nonneg_right h.2 hβ.le
    change ((r : ℝ) - expectedClipped r L) / β ≤
      (β * Q) * min 1 ((β * Q) ^ L / (L.factorial : ℝ)) / β at hdiv
    calc
      ((r : ℝ) - expectedClipped r L) / β ≤
          (β * Q) * min 1 ((β * Q) ^ L / (L.factorial : ℝ)) / β := hdiv
      _ = Q * min 1 ((β * Q) ^ L / (L.factorial : ℝ)) := by
        field_simp
        ring

end IndirectMultipliers.CountTail
