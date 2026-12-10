import IndirectMultipliers.MinAggregation
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Real.Archimedean

/-! Literal minimax reconstruction errors for maximum and minimum aggregation
on the common Cartesian box `[0,W]^(n+1)`. -/

namespace IndirectMultipliers.AggregateMinimax

open IndirectMultipliers.MaxAggregation IndirectMultipliers.MinAggregation

def PriceBox (n : ℕ) (W : ℝ) :=
  {w : Fin (n + 1) → ℝ // ∀ i, 0 ≤ w i ∧ w i ≤ W}

def maxLowBox (n : ℕ) (W : ℝ) (hW : 0 ≤ W) : PriceBox n W :=
  ⟨maxLow n W, by
    intro i
    by_cases hi : i = 0 <;> simp [maxLow, hi, hW]⟩

def maxHighBox (n : ℕ) (W : ℝ) (hW : 0 ≤ W) : PriceBox n W :=
  ⟨maxHigh n W, by intro i; simp [maxHigh, hW]⟩

def minLowBox (n : ℕ) (W : ℝ) (hW : 0 ≤ W) : PriceBox n W :=
  ⟨minLow n W, complement_box W (maxHigh n W)
    (by intro i; simp [maxHigh, hW])⟩

def minHighBox (n : ℕ) (W : ℝ) (hW : 0 ≤ W) : PriceBox n W :=
  ⟨minHigh n W, complement_box W (maxLow n W)
    (by
      intro i
      by_cases hi : i = 0 <;> simp [maxLow, hi, hW])⟩

noncomputable def maxMinimaxError (n : ℕ) (W : ℝ) : ℝ :=
  sInf {e : ℝ | ∃ f : ℝ → ℝ,
    ∀ w : PriceBox n W, |f (maxMetric w.val) - total w.val| ≤ e}

noncomputable def minMinimaxError (n : ℕ) (W : ℝ) : ℝ :=
  sInf {e : ℝ | ∃ f : ℝ → ℝ,
    ∀ w : PriceBox n W, |f (minMetric w.val) - total w.val| ≤ e}

theorem max_minimax_error_eq (n : ℕ) (W : ℝ) (hW : 0 ≤ W) :
    maxMinimaxError n W = (n : ℝ) * W / 2 := by
  let E : Set ℝ := {e | ∃ f : ℝ → ℝ,
    ∀ w : PriceBox n W, |f (maxMetric w.val) - total w.val| ≤ e}
  have hupper : (n : ℝ) * W / 2 ∈ E := by
    refine ⟨fun m => (n + 2 : ℝ) * m / 2, ?_⟩
    intro w
    exact max_midpoint_error w.val W w.property
  have hlower : ∀ e ∈ E, (n : ℝ) * W / 2 ≤ e := by
    intro e he
    obtain ⟨f, hf⟩ := he
    have h₀ := hf (maxLowBox n W hW)
    have h₁ := hf (maxHighBox n W hW)
    have hmax := max_le h₀ h₁
    exact (max_decoder_lower W hW f).trans hmax
  have hE : E = Set.Ici ((n : ℝ) * W / 2) := by
    ext e
    constructor
    · exact hlower e
    · intro he
      obtain ⟨f, hf⟩ := hupper
      exact ⟨f, fun w => (hf w).trans he⟩
  change sInf E = _
  rw [hE, csInf_Ici]

theorem min_minimax_error_eq (n : ℕ) (W : ℝ) (hW : 0 ≤ W) :
    minMinimaxError n W = (n : ℝ) * W / 2 := by
  let E : Set ℝ := {e | ∃ f : ℝ → ℝ,
    ∀ w : PriceBox n W, |f (minMetric w.val) - total w.val| ≤ e}
  have hupper : (n : ℝ) * W / 2 ∈ E := by
    refine ⟨fun m => ((n + 2 : ℝ) * m + (n : ℝ) * W) / 2, ?_⟩
    intro w
    exact min_midpoint_error w.val W w.property
  have hlower : ∀ e ∈ E, (n : ℝ) * W / 2 ≤ e := by
    intro e he
    obtain ⟨f, hf⟩ := he
    have h₀ := hf (minLowBox n W hW)
    have h₁ := hf (minHighBox n W hW)
    have hmax := max_le h₀ h₁
    exact (min_decoder_lower W hW f).trans hmax
  have hE : E = Set.Ici ((n : ℝ) * W / 2) := by
    ext e
    constructor
    · exact hlower e
    · intro he
      obtain ⟨f, hf⟩ := hupper
      exact ⟨f, fun w => (hf w).trans he⟩
  change sInf E = _
  rw [hE, csInf_Ici]

end IndirectMultipliers.AggregateMinimax
