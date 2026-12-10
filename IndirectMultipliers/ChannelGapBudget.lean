import IndirectMultipliers.BinaryGapAccuracy
import IndirectMultipliers.FeedbackVolume

/-! The common scalar-moment substitution and integer horizon in Corollary 14a.
The stochastic gap theorem supplies the input inequality after the chosen
decoder's conditional moment bounds have been established. -/

namespace IndirectMultipliers.ChannelGapBudget

noncomputable def horizon (coefficient floor ε : ℝ) : ℕ :=
  max 1 ⌈coefficient ^ 2 / (ε - floor) ^ 2⌉₊

/-- At a fixed history, a Euclidean squared norm sums the scalar second
moments. The entries below are those conditional means, biases and variances. -/
theorem uniform_oracle_constants {d : ℕ} (mean bias variance : Fin d → ℝ)
    (a v Q H C : ℝ)
    (hb : ∀ i, |bias i| ≤ a) (hv : ∀ i, variance i ≤ v)
    (hm : ∀ i, |mean i| ≤ Q) :
    (∑ i, (bias i) ^ 2) ≤ (d : ℝ) * a ^ 2 ∧
    (∑ i, variance i) ≤ (d : ℝ) * v ∧
    2 * H ^ 2 + 2 * (∑ i : Fin d, ((mean i) ^ 2 + variance i)) + C ^ 2 ≤
      2 * H ^ 2 + 2 * (d : ℝ) * (Q ^ 2 + v) + C ^ 2 := by
  have sum_const_bound (f : Fin d → ℝ) (c : ℝ) (hf : ∀ i, f i ≤ c) :
      (∑ i, f i) ≤ (d : ℝ) * c := by
    calc
      (∑ i, f i) ≤ ∑ _i : Fin d, c := Finset.sum_le_sum (fun i _ => hf i)
      _ = (d : ℝ) * c := by simp
  have hsecond := sum_const_bound (fun i => (mean i) ^ 2 + variance i)
    (Q ^ 2 + v) (fun i => add_le_add
      (sq_le_sq' (abs_le.mp (hm i)).1 (abs_le.mp (hm i)).2) (hv i))
  refine ⟨sum_const_bound _ _ (fun i => ?_), sum_const_bound _ _ hv, by linarith⟩
  exact sq_le_sq' (abs_le.mp (hb i)).1 (abs_le.mp (hb i)).2

/-- Optimizing the two projected-gradient terms retains the additive bias. -/
theorem optimal_step_bound {T : ℕ} (hT : 0 < T) (D G V b gap : ℝ)
    (hD : 0 < D) (hG : 0 < G) (hV : 0 ≤ V)
    (hgap : gap ≤
      D ^ 2 / (2 * (D / (G * Real.sqrt T)) * T) +
      (D / (G * Real.sqrt T)) * G ^ 2 / 2 +
      D * Real.sqrt (V / T) + D * b) :
    gap ≤ D * (G + Real.sqrt V) / Real.sqrt T + D * b := by
  have hTpos : 0 < (T : ℝ) := by exact_mod_cast hT
  let S := Real.sqrt (T : ℝ)
  have hSpos : 0 < S := Real.sqrt_pos.2 hTpos
  have hSsq : S ^ 2 = T := Real.sq_sqrt hTpos.le
  have hcore :
      D ^ 2 / (2 * (D / (G * S)) * T) + (D / (G * S)) * G ^ 2 / 2 =
      D * G / S := by
    rw [← hSsq]
    field_simp
    ring
  change gap ≤ D ^ 2 / (2 * (D / (G * S)) * T) + (D / (G * S)) * G ^ 2 / 2 +
    D * Real.sqrt (V / T) + D * b at hgap
  rw [hcore, Real.sqrt_div hV] at hgap
  change gap ≤ D * G / S + D * (Real.sqrt V / S) + D * b at hgap
  change gap ≤ D * (G + Real.sqrt V) / S + D * b
  convert hgap using 1
  ring

/-- At the prescribed integer horizon the rate is at most ε, and the
expected sum of scalar field charges is bounded independently of coupling. -/
theorem accuracy_and_payload {d : ℕ} (coefficient floor ε gap cost : ℝ)
    (hmargin : floor < ε)
    (hgap : gap ≤ coefficient / Real.sqrt (horizon coefficient floor ε) + floor)
    (bits : Fin (horizon coefficient floor ε) → Fin d → ℝ)
    (hbits : ∀ t i, bits t i ≤ cost) :
    gap ≤ ε ∧ (∑ t, ∑ i, bits t i) ≤
      (horizon coefficient floor ε : ℝ) * (d : ℝ) * cost := by
  let T := horizon coefficient floor ε
  have hT : 1 ≤ T := le_max_left _ _
  have hTpos : 0 < (T : ℝ) := by exact_mod_cast hT
  have hSpos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hTpos
  have hδ : 0 < ε - floor := sub_pos.mpr hmargin
  let r := coefficient ^ 2 / (ε - floor) ^ 2
  have hceil : ⌈r⌉₊ ≤ T := le_max_right _ _
  have hlo : r ≤ (T : ℝ) := (Nat.le_ceil r).trans (by exact_mod_cast hceil)
  have hsq : coefficient ^ 2 ≤ ((ε - floor) * Real.sqrt (T : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hTpos.le, mul_comm]
    exact (div_le_iff₀ (sq_pos_of_pos hδ)).mp hlo
  have hprod : 0 ≤ (ε - floor) * Real.sqrt (T : ℝ) := by positivity
  have hle : coefficient ≤ (ε - floor) * Real.sqrt (T : ℝ) := by nlinarith
  have hrate := (div_le_iff₀ hSpos).mpr hle
  change gap ≤ coefficient / Real.sqrt (T : ℝ) + floor at hgap
  exact ⟨by linarith, FeedbackVolume.total_expected_payload_le bits cost hbits⟩

/-- The exact ceiling convention used for the experimental capped binary
decoder gives the geometric decay required by the manuscript's certificate. -/
theorem binary_cap_decay (ρ T : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hT : 1 ≤ T) :
    ρ ^ (max 1 ⌈Real.log T / (2 * |Real.log ρ|)⌉₊) ≤ 1 / Real.sqrt T := by
  let x := Real.log T / (2 * |Real.log ρ|)
  have hlogρ := Real.log_neg hρ₀ hρ₁
  have habs : 0 < |Real.log ρ| := abs_pos.mpr (ne_of_lt hlogρ)
  have hden : 0 < 2 * |Real.log ρ| := by positivity
  have hK : ⌈x⌉₊ ≤ max 1 ⌈x⌉₊ := le_max_right _ _
  have hx : x ≤ (max 1 ⌈x⌉₊ : ℕ) :=
    (Nat.le_ceil x).trans (by exact_mod_cast hK)
  have hcap := (div_le_iff₀ hden).mp hx
  rw [abs_of_neg hlogρ] at hcap
  apply FeedbackAsymptotic.geometric_cap_decay ρ T _ hρ₀ hT
  change Real.log T ≤ -2 * (max 1 ⌈x⌉₊ : ℕ) * Real.log ρ
  linarith only [hcap]

end IndirectMultipliers.ChannelGapBudget
