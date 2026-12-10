import Mathlib.Probability.Distributions.Poisson
import Mathlib.Tactic.Linarith

/-!
The zero-event identifiability step for the saturated Poisson-count channel.
The full superposition, bias, variance and Fisher-information claims of
Proposition `prop:count` are not formalized here.
-/

namespace IndirectMultipliers.CountChannel

open scoped NNReal ENNReal
open ProbabilityTheory

theorem clipped_zero_iff_zero (L n : ℕ) (hL : 0 < L) :
    min L n = 0 ↔ n = 0 := by
  omega

theorem poisson_mass_zero (r : ℝ≥0) :
    poissonPMFReal r 0 = Real.exp (-(r : ℝ)) := by
  simp [poissonPMFReal]

theorem clipped_zero_event (L : ℕ) (hL : 0 < L) :
    {n : ℕ | min L n = 0} = ({0} : Set ℕ) := by
  ext n
  change min L n = 0 ↔ n = 0
  exact clipped_zero_iff_zero L n hL

theorem clipped_poisson_zero_probability (r : ℝ≥0)
    (L : ℕ) (hL : 0 < L) :
    poissonMeasure r {n : ℕ | min L n = 0} =
      ENNReal.ofReal (Real.exp (-(r : ℝ))) := by
  rw [clipped_zero_event L hL]
  rw [poissonMeasure, PMF.toMeasure_apply_singleton]
  · change ENNReal.ofReal (poissonPMFReal r 0) =
      ENNReal.ofReal (Real.exp (-(r : ℝ)))
    rw [poisson_mass_zero]
  · exact measurableSet_singleton 0

theorem zero_probability_identifies_rate (r s : ℝ≥0)
    (h : poissonPMFReal r 0 = poissonPMFReal s 0) : r = s := by
  rw [poisson_mass_zero, poisson_mass_zero] at h
  have hr : (r : ℝ) = (s : ℝ) := by
    have hneg := Real.exp_injective h
    linarith
  exact_mod_cast hr

theorem zero_probability_identifies_price (β q q' : ℝ)
    (hβ : 0 < β)
    (h : Real.exp (-(β * q)) = Real.exp (-(β * q'))) : q = q' := by
  have hr := Real.exp_injective h
  nlinarith

theorem clipped_count_loss (L C : ℕ) :
    C - min L C = C - L := by
  omega

theorem clipped_count_loss_le (L C : ℕ) :
    C - L ≤ if L < C then C else 0 := by
  split_ifs <;> omega

end IndirectMultipliers.CountChannel
