import IndirectMultipliers.Quantization
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Equal-width midpoint quantizers witnessing the deterministic bounds. -/

namespace IndirectMultipliers.QuantizationAttainment

/-- Saturate the natural floor at the last of `K` cells. -/
noncomputable def unitCellIndex (K : ℕ) (hK : 0 < K) (r : ℝ) : Fin K :=
  ⟨min ⌊r⌋₊ (K - 1), by omega⟩

theorem unitCell_bounds (K : ℕ) (hK : 0 < K) (r : ℝ)
    (hr0 : 0 ≤ r) (hrK : r ≤ (K : ℝ)) :
    ((unitCellIndex K hK r : Fin K).val : ℝ) ≤ r ∧
      r ≤ ((unitCellIndex K hK r : Fin K).val : ℝ) + 1 := by
  have hfK : ⌊r⌋₊ ≤ K := Nat.floor_le_of_le hrK
  by_cases hlt : ⌊r⌋₊ < K
  · have hidx : (unitCellIndex K hK r).val = ⌊r⌋₊ := by
      simp [unitCellIndex, min_eq_left (by omega : ⌊r⌋₊ ≤ K - 1)]
    rw [hidx]
    exact ⟨Nat.floor_le hr0, (Nat.lt_floor_add_one r).le⟩
  · have hfEq : ⌊r⌋₊ = K := by omega
    have hrEq : r = (K : ℝ) := le_antisymm hrK (by
      rw [← hfEq]
      exact Nat.floor_le hr0)
    have hidx : (unitCellIndex K hK r).val = K - 1 := by
      simp [unitCellIndex, hfEq, min_eq_right (by omega : K - 1 ≤ K)]
    rw [hidx, hrEq]
    constructor
    · exact_mod_cast Nat.sub_le K 1
    · norm_cast
      omega

noncomputable def midpointEncoder (K : ℕ) (hK : 0 < K)
    (Q : ℝ) (_hQ : 0 < Q) (x : ℝ) : Fin K :=
  unitCellIndex K hK ((K : ℝ) * x / Q)

noncomputable def midpointDecoder (K : ℕ) (Q : ℝ) (i : Fin K) : ℝ :=
  ((i.val : ℝ) + 1 / 2) * (Q / (K : ℝ))

/-- The matching upper bound in `cor:globalquant`, including `x = Q`. -/
theorem midpoint_error_bound (K : ℕ) (hK : 0 < K)
    (Q : ℝ) (hQ : 0 < Q) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) Q) :
    |midpointDecoder K Q (midpointEncoder K hK Q hQ x) - x| ≤
      Q / (2 * (K : ℝ)) := by
  let d : ℝ := Q / (K : ℝ)
  let r : ℝ := (K : ℝ) * x / Q
  let i : Fin K := unitCellIndex K hK r
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hd : 0 < d := div_pos hQ hKr
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg hKr.le hx.1) hQ.le
  have hrK : r ≤ (K : ℝ) := by
    dsimp [r]
    apply (div_le_iff₀ hQ).mpr
    nlinarith [mul_le_mul_of_nonneg_left hx.2 hKr.le]
  obtain ⟨hlo, hhi⟩ := unitCell_bounds K hK r hr0 hrK
  have hxrd : x = r * d := by
    dsimp [r, d]
    field_simp
  have hmid : midpointDecoder K Q i = ((i.val : ℝ) + 1 / 2) * d := rfl
  have hlo' := mul_le_mul_of_nonneg_right hlo hd.le
  have hhi' := mul_le_mul_of_nonneg_right hhi hd.le
  change |midpointDecoder K Q i - x| ≤ _
  rw [hmid, hxrd]
  have hbound : |((i.val : ℝ) + 1 / 2) * d - r * d| ≤ d / 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [hlo', hhi']
  calc
    |((i.val : ℝ) + 1 / 2) * d - r * d| ≤ d / 2 := hbound
    _ = Q / (2 * (K : ℝ)) := by dsimp [d]; ring

/-- Each resource uses its own width and alphabet. A zero-width coordinate
always sends symbol zero. -/
noncomputable def localMidpointEncoder {M : ℕ}
    (W : Fin M → ℝ) (Kr : Fin M → ℕ) (hKr : ∀ r, 0 < Kr r)
    (r : Fin M) (x : ℝ) : Fin (Kr r) :=
  if h : 0 < W r then midpointEncoder (Kr r) (hKr r) (W r) h x
  else ⟨0, hKr r⟩

noncomputable def localMidpointDecoder {M : ℕ}
    (W : Fin M → ℝ) (Kr : Fin M → ℕ)
    (r : Fin M) (i : Fin (Kr r)) : ℝ :=
  midpointDecoder (Kr r) (W r) i

theorem local_midpoint_error_bound {M : ℕ}
    (W : Fin M → ℝ) (hW : ∀ r, 0 ≤ W r)
    (Kr : Fin M → ℕ) (hKr : ∀ r, 0 < Kr r)
    (r : Fin M) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (W r)) :
    |localMidpointDecoder W Kr r (localMidpointEncoder W Kr hKr r x) - x| ≤
      W r / (2 * (Kr r : ℝ)) := by
  by_cases h : 0 < W r
  · simpa [localMidpointDecoder, localMidpointEncoder, h] using
      midpoint_error_bound (Kr r) (hKr r) (W r) h x hx
  · have hzero : W r = 0 := le_antisymm (le_of_not_gt h) (hW r)
    have hxzero : x = 0 := by rw [hzero] at hx; exact le_antisymm hx.2 hx.1
    simp [localMidpointDecoder, localMidpointEncoder, h, hzero, hxzero,
      midpointDecoder]

/-- The full tuple of local symbols (or their exact reconstructed sum) attains
the local-alphabet term of `thm:localquant`. -/
theorem local_midpoint_sum_error_bound {M : ℕ}
    (W : Fin M → ℝ) (hW : ∀ r, 0 ≤ W r)
    (Kr : Fin M → ℕ) (hKr : ∀ r, 0 < Kr r)
    (w : Fin M → ℝ) (hw : ∀ r, w r ∈ Set.Icc (0 : ℝ) (W r)) :
    |(∑ r : Fin M,
        localMidpointDecoder W Kr r (localMidpointEncoder W Kr hKr r (w r))) -
      (∑ r : Fin M, w r)| ≤
        (∑ r : Fin M, W r / (Kr r : ℝ)) / 2 := by
  have hpoint (r : Fin M) :
      |localMidpointDecoder W Kr r (localMidpointEncoder W Kr hKr r (w r)) -
        w r| ≤ W r / (2 * (Kr r : ℝ)) :=
    local_midpoint_error_bound W hW Kr hKr r (w r) (hw r)
  have habs := (Finset.abs_sum_le_sum_abs (s := (Finset.univ : Finset (Fin M)))
    (f := fun r =>
      localMidpointDecoder W Kr r (localMidpointEncoder W Kr hKr r (w r)) - w r))
  rw [Finset.sum_sub_distrib] at habs
  calc
    |(∑ r : Fin M,
        localMidpointDecoder W Kr r (localMidpointEncoder W Kr hKr r (w r))) -
      (∑ r : Fin M, w r)| ≤
        ∑ r : Fin M,
          |localMidpointDecoder W Kr r (localMidpointEncoder W Kr hKr r (w r)) -
            w r| := habs
    _ ≤ ∑ r : Fin M, W r / (2 * (Kr r : ℝ)) := by
      apply Finset.sum_le_sum
      intro r _
      exact hpoint r
    _ = (∑ r : Fin M, W r / (Kr r : ℝ)) / 2 := by
      calc
        (∑ r : Fin M, W r / (2 * (Kr r : ℝ))) =
            ∑ r : Fin M, (W r / (Kr r : ℝ)) / 2 := by
          apply Finset.sum_congr rfl
          intro r _
          ring
        _ = (∑ r : Fin M, W r / (Kr r : ℝ)) / 2 := by
          simp only [div_eq_mul_inv]
          rw [Finset.sum_mul]

end IndirectMultipliers.QuantizationAttainment
