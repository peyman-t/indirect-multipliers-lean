import Mathlib.Probability.Distributions.Poisson
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A discrete variance-contraction lemma for a nonexpansive clipping map. -/

namespace IndirectMultipliers.WeightedVariance

noncomputable def mean (p X : ℕ → ℝ) : ℝ := ∑' n, X n * p n

noncomputable def second (p X : ℕ → ℝ) : ℝ := ∑' n, X n ^ 2 * p n

noncomputable def variance (p X : ℕ → ℝ) : ℝ :=
  second p X - (mean p X) ^ 2

private theorem centered_summable (p X : ℕ → ℝ) (a : ℝ)
    (hp : Summable p)
    (h1 : Summable (fun n => X n * p n))
    (h2 : Summable (fun n => X n ^ 2 * p n)) :
    Summable (fun n => (X n - a) ^ 2 * p n) := by
  have hfun : (fun n => (X n - a) ^ 2 * p n) =
      (fun n => X n ^ 2 * p n - (2 * a) * (X n * p n) +
        a ^ 2 * p n) := by
    funext n
    ring
  rw [hfun]
  exact (h2.sub (h1.mul_left (2 * a))).add (hp.mul_left (a ^ 2))

theorem centered_second_identity (p X : ℕ → ℝ) (a : ℝ)
    (hp : Summable p) (hpsum : (∑' n, p n) = 1)
    (h1 : Summable (fun n => X n * p n))
    (h2 : Summable (fun n => X n ^ 2 * p n)) :
    (∑' n, (X n - a) ^ 2 * p n) =
      variance p X + (mean p X - a) ^ 2 := by
  have hfun : (fun n => (X n - a) ^ 2 * p n) =
      (fun n => X n ^ 2 * p n - (2 * a) * (X n * p n) +
        a ^ 2 * p n) := by
    funext n
    ring
  rw [hfun, Summable.tsum_add (h2.sub (h1.mul_left (2 * a)))
    (hp.mul_left (a ^ 2)), Summable.tsum_sub h2 (h1.mul_left (2 * a)),
    tsum_mul_left, tsum_mul_left, hpsum]
  unfold variance mean second
  ring

theorem variance_contraction (p X Y : ℕ → ℝ) (a : ℝ)
    (hp0 : ∀ n, 0 ≤ p n) (hp : Summable p)
    (hpsum : (∑' n, p n) = 1)
    (hX1 : Summable (fun n => X n * p n))
    (hX2 : Summable (fun n => X n ^ 2 * p n))
    (hY1 : Summable (fun n => Y n * p n))
    (hY2 : Summable (fun n => Y n ^ 2 * p n))
    (hcontract : ∀ n, (Y n - a) ^ 2 ≤ (X n - mean p X) ^ 2) :
    variance p Y ≤ variance p X := by
  have hterm (n : ℕ) :
      (Y n - a) ^ 2 * p n ≤ (X n - mean p X) ^ 2 * p n :=
    mul_le_mul_of_nonneg_right (hcontract n) (hp0 n)
  have hsum := (centered_summable p Y a hp hY1 hY2).tsum_le_tsum hterm
    (centered_summable p X (mean p X) hp hX1 hX2)
  rw [centered_second_identity p Y a hp hpsum hY1 hY2,
    centered_second_identity p X (mean p X) hp hpsum hX1 hX2] at hsum
  nlinarith [sq_nonneg (mean p Y - a)]

end IndirectMultipliers.WeightedVariance
