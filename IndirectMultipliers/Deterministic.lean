import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
Formal audit of the deterministic claims in the manuscript.  The theorems here
are independent of finiteness or measurability assumptions unless stated.
-/

namespace IndirectMultipliers

/-- A scalar price can be decoded exactly from a metric precisely when it is
constant on every metric fiber.  This is Theorem `thm:ident`. -/
theorem exact_decoding_iff {Θ Μ : Type*} (A : Θ → Μ) (q : Θ → ℝ) :
    (∃ f : Μ → ℝ, ∀ θ, f (A θ) = q θ) ↔
      ∀ θ θ', A θ = A θ' → q θ = q θ' := by
  classical
  constructor
  · rintro ⟨f, hf⟩ θ θ' hA
    calc
      q θ = f (A θ) := (hf θ).symm
      _ = f (A θ') := congrArg f hA
      _ = q θ' := hf θ'
  · intro h
    let f : Μ → ℝ := fun m =>
      if hm : ∃ θ, A θ = m then q (Classical.choose hm) else 0
    refine ⟨f, ?_⟩
    intro θ
    have hm : ∃ t, A t = A θ := ⟨θ, rfl⟩
    have hchosen : A (Classical.choose hm) = A θ := Classical.choose_spec hm
    change (if hm' : ∃ t, A t = A θ then q (Classical.choose hm') else 0) = q θ
    rw [dif_pos hm]
    exact h _ _ hchosen

/-- Any decoder with uniform error `e` assigns prices in the same fiber a
diameter at most `2e`; this is the converse half of `thm:minimax`. -/
theorem fiber_diameter_le_two_error {Θ Μ : Type*} (A : Θ → Μ)
    (q : Θ → ℝ) (f : Μ → ℝ) (e : ℝ)
    (he : ∀ θ, |f (A θ) - q θ| ≤ e)
    (θ θ' : Θ) (hA : A θ = A θ') :
    |q θ - q θ'| ≤ 2 * e := by
  have h₁ := abs_le.mp (he θ)
  have h₂ := abs_le.mp (he θ')
  rw [← hA] at h₂
  apply abs_le.mpr
  constructor <;> linarith

/-- The midpoint of any valid lower and upper fiber envelopes has error no
greater than half the width.  Applying this to infimum and supremum envelopes
is the constructive half of `thm:minimax`. -/
theorem midpoint_decoder_error {Θ Μ : Type*} (A : Θ → Μ)
    (q : Θ → ℝ) (lo hi : Μ → ℝ)
    (hlo : ∀ θ, lo (A θ) ≤ q θ)
    (hhi : ∀ θ, q θ ≤ hi (A θ)) (θ : Θ) :
    |(lo (A θ) + hi (A θ)) / 2 - q θ| ≤
      (hi (A θ) - lo (A θ)) / 2 := by
  apply abs_le.mpr
  constructor <;> linarith [hlo θ, hhi θ]

/-- Exact threshold form of Theorem `thm:minimax`: a uniform scalar decoding
error `e` is achievable if and only if every fiber has diameter at most `2e`.
The boundedness hypothesis ensures that the supremum used to construct the
decoder is finite. Taking the infimum over `e` gives the displayed minimax
identity in the paper. -/
theorem uniform_error_iff_fiber_diameter {Θ Μ : Type*} (A : Θ → Μ)
    (q : Θ → ℝ) (hqb : BddAbove (Set.range q)) (e : ℝ) :
    (∃ f : Μ → ℝ, ∀ θ, |f (A θ) - q θ| ≤ e) ↔
      ∀ θ θ', A θ = A θ' → |q θ - q θ'| ≤ 2 * e := by
  classical
  constructor
  · rintro ⟨f, hf⟩ θ θ' hA
    exact fiber_diameter_le_two_error A q f e hf θ θ' hA
  · intro hd
    let S : Μ → Set ℝ := fun m => {v | ∃ θ, A θ = m ∧ v = q θ - e}
    let f : Μ → ℝ := fun m => sSup (S m)
    refine ⟨f, ?_⟩
    intro θ
    have hnon : (S (A θ)).Nonempty := by
      refine ⟨q θ - e, ?_⟩
      exact ⟨θ, rfl, rfl⟩
    have hbounded : BddAbove (S (A θ)) := by
      obtain ⟨ub, hub⟩ := hqb
      refine ⟨ub - e, ?_⟩
      intro v hv
      obtain ⟨t, _, hv⟩ := hv
      have hqt : q t ≤ ub := hub ⟨t, rfl⟩
      rw [hv]
      linarith
    have hlow : q θ - e ≤ f (A θ) := by
      apply le_csSup hbounded
      exact ⟨θ, rfl, rfl⟩
    have hhigh : f (A θ) ≤ q θ + e := by
      apply csSup_le hnon
      intro v hv
      obtain ⟨t, ht, hv⟩ := hv
      have hpair := (abs_le.mp (hd t θ ht)).2
      rw [hv]
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Completing the square in the local quadratic objective. -/
theorem quadratic_regret_identity (a q μ x : ℝ) (hμ : μ ≠ 0) :
    (a * ((a - q) / μ) - μ * ((a - q) / μ)^2 / 2 -
        q * ((a - q) / μ)) - (a * x - μ * x^2 / 2 - q * x) =
      μ * (x - (a - q) / μ)^2 / 2 := by
  field_simp
  ring

/-- The pointwise two-price quadratic decision lower bound, the deterministic
core of Proposition `prop:regret`. The average form can be integrated against
any decision distribution, so it also supplies the randomized lower bound. -/
theorem two_price_average_regret (a q₀ q₁ μ x : ℝ) (hμ : 0 < μ) :
    (q₁ - q₀)^2 / (8 * μ) ≤
      ((μ * (x - (a - q₀) / μ)^2 / 2) +
        (μ * (x - (a - q₁) / μ)^2 / 2)) / 2 := by
  let u : ℝ := (a - q₀) / μ
  let v : ℝ := (a - q₁) / μ
  have hgap : μ * (u - v)^2 / 8 = (q₁ - q₀)^2 / (8 * μ) := by
    dsimp [u, v]
    field_simp
    ring
  rw [← hgap]
  have hsq : (u - v)^2 ≤ 2 * ((x - u)^2 + (x - v)^2) := by
    nlinarith [sq_nonneg (2*x-u-v)]
  have hscaled := mul_le_mul_of_nonneg_left hsq (show 0 ≤ μ / 8 by positivity)
  nlinarith

/-- A deterministic decision suffers at least the same lower bound under one
of the two hidden prices. -/
theorem two_price_pointwise_regret (a q₀ q₁ μ x : ℝ) (hμ : 0 < μ) :
    (q₁ - q₀)^2 / (8 * μ) ≤
      max (μ * (x - (a - q₀) / μ)^2 / 2)
        (μ * (x - (a - q₁) / μ)^2 / 2) := by
  let u : ℝ := (a - q₀) / μ
  let v : ℝ := (a - q₁) / μ
  have hgap : μ * (u - v)^2 / 8 = (q₁ - q₀)^2 / (8 * μ) := by
    dsimp [u, v]
    field_simp
    ring
  rw [← hgap]
  have hsq : (u - v)^2 ≤ 2 * ((x - u)^2 + (x - v)^2) := by
    nlinarith [sq_nonneg (2*x-u-v)]
  have hscaled := mul_le_mul_of_nonneg_left hsq (show 0 ≤ μ / 8 by positivity)
  have hleft := le_max_left (μ * (x-u)^2 / 2) (μ * (x-v)^2 / 2)
  have hright := le_max_right (μ * (x-u)^2 / 2) (μ * (x-v)^2 / 2)
  nlinarith

end IndirectMultipliers
