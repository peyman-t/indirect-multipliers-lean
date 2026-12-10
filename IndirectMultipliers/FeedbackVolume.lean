import IndirectMultipliers.DeadlineLimited

/-! Exact feedback-payload bounds for fixed scale `β = 1/Q`. -/

namespace IndirectMultipliers.FeedbackVolume

open IndirectMultipliers

theorem capped_expected_payload_le_e
    (Q q p : ℝ) (K : ℕ)
    (hQ : 0 < Q) (hq₀ : 0 ≤ q) (hqQ : q ≤ Q)
    (hp : p = 1 - Real.exp (-(Q⁻¹) * q)) :
    (∑' n : ℕ, (1 - p) * p ^ n * cappedProbeCount K n) ≤
      Real.exp 1 := by
  have hβ : 0 < Q⁻¹ := inv_pos.mpr hQ
  have hbase :=
    (deadline_limited_bias_and_probes Q⁻¹ p q Q K hβ hq₀ hqQ hp).2.2
  have hratio : q / Q ≤ 1 := (div_le_one hQ).2 hqQ
  have hβq : Q⁻¹ * q ≤ 1 := by
    simpa only [div_eq_mul_inv, mul_comm] using hratio
  exact hbase.trans (Real.exp_le_exp.mpr hβq)

theorem total_expected_payload_le
    {T d : ℕ} (B : Fin T → Fin d → ℝ) (c : ℝ)
    (hB : ∀ t i, B t i ≤ c) :
    (∑ t : Fin T, ∑ i : Fin d, B t i) ≤
      (T : ℝ) * (d : ℝ) * c := by
  have hper (t : Fin T) :
      (∑ i : Fin d, B t i) ≤ (d : ℝ) * c := by
    calc
      (∑ i : Fin d, B t i) ≤ ∑ _i : Fin d, c :=
        Finset.sum_le_sum (fun i _ => hB t i)
      _ = (d : ℝ) * c := by simp [mul_comm]
  calc
    (∑ t : Fin T, ∑ i : Fin d, B t i) ≤
        ∑ _t : Fin T, (d : ℝ) * c :=
          Finset.sum_le_sum (fun t _ => hper t)
    _ = (T : ℝ) * (d : ℝ) * c := by simp [mul_assoc]

theorem capped_worst_case_payload_le
    {T d : ℕ} (K : ℕ) (n : Fin T → Fin d → ℕ) :
    (∑ t : Fin T, ∑ i : Fin d, cappedProbeCount K (n t i)) ≤
      (T : ℝ) * (d : ℝ) * K := by
  apply total_expected_payload_le
  intro t i
  change ((min (n t i + 1) K : ℕ) : ℝ) ≤ (K : ℝ)
  exact_mod_cast Nat.min_le_right _ _

end IndirectMultipliers.FeedbackVolume
