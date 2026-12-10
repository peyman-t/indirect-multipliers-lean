import IndirectMultipliers.FeedbackVolume
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
Explicit finite inequalities behind the feedback-volume asymptotics. These
avoid hiding dimension-dependent constants in `O` notation.
-/

namespace IndirectMultipliers.FeedbackAsymptotic

open IndirectMultipliers.FeedbackVolume

/-- A logarithmic cap gives the manuscript's `T⁻¹ᐟ²` geometric truncation
factor. -/
theorem geometric_cap_decay (ρ T : ℝ) (K : ℕ)
    (hρ₀ : 0 < ρ) (hT : 1 ≤ T)
    (hcap : Real.log T ≤ -2 * (K : ℝ) * Real.log ρ) :
    ρ ^ K ≤ 1 / Real.sqrt T := by
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hpow : ρ ^ K = Real.exp ((K : ℝ) * Real.log ρ) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ₀]
    congr 1
    ring
  have harg : (K : ℝ) * Real.log ρ ≤ -Real.log T / 2 := by
    nlinarith [hcap]
  have hsqrt : Real.exp (-Real.log T / 2) = 1 / Real.sqrt T := by
    have heq : -Real.log T / 2 = -Real.log (Real.sqrt T) := by
      rw [Real.log_sqrt hTpos.le]
      ring
    rw [heq, Real.exp_neg, Real.exp_log (Real.sqrt_pos.2 hTpos)]
    simp [one_div]
  calc
    ρ ^ K = Real.exp ((K : ℝ) * Real.log ρ) := hpow
    _ ≤ Real.exp (-Real.log T / 2) := Real.exp_le_exp.mpr harg
    _ = 1 / Real.sqrt T := hsqrt

/-- An integer cap with one guard probe. -/
noncomputable def logarithmicCap (ρ T : ℝ) : ℕ :=
  ⌈Real.log T / (2 * |Real.log ρ|)⌉₊ + 1

theorem logarithmicCap_pos (ρ T : ℝ) : 0 < logarithmicCap ρ T := by
  simp [logarithmicCap]

theorem logarithmicCap_bounds (ρ T : ℝ)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hT : 1 ≤ T) :
    Real.log T ≤ -2 * (logarithmicCap ρ T : ℝ) * Real.log ρ ∧
      (logarithmicCap ρ T : ℝ) ≤
        Real.log T / (2 * |Real.log ρ|) + 2 := by
  let x : ℝ := Real.log T / (2 * |Real.log ρ|)
  have hlogρ : Real.log ρ < 0 := Real.log_neg hρ₀ hρ₁
  have habspos : 0 < |Real.log ρ| := abs_pos.mpr (ne_of_lt hlogρ)
  have hden : 0 < 2 * |Real.log ρ| := by positivity
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT
  have hx : 0 ≤ x := div_nonneg hlogT hden.le
  have hceil : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hceil2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have habs : |Real.log ρ| = -Real.log ρ := abs_of_neg hlogρ
  have hmul : Real.log T ≤ (⌈x⌉₊ : ℝ) * (2 * |Real.log ρ|) := by
    have := (div_le_iff₀ hden).mp hceil
    simpa [x, mul_comm] using this
  constructor
  · simp only [logarithmicCap, Nat.cast_add, Nat.cast_one]
    change Real.log T ≤ -2 * ((⌈x⌉₊ : ℝ) + 1) * Real.log ρ
    rw [habs] at hmul
    nlinarith [hmul]
  · simp only [logarithmicCap, Nat.cast_add, Nat.cast_one]
    change (⌈x⌉₊ : ℝ) + 1 ≤ x + 2
    linarith

/-- The explicit cap also makes the manuscript's truncation-bias term at most
a fixed constant times `1/√T`. -/
theorem logarithmicCap_bias_factor (β ρ T : ℝ)
    (hβ : 0 < β) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hT : 1 ≤ T) :
    ρ ^ (logarithmicCap ρ T + 1) /
        (β * ((logarithmicCap ρ T : ℝ) + 1) * (1 - ρ)) ≤
      1 / (β * (1 - ρ) * Real.sqrt T) := by
  let K := logarithmicCap ρ T
  have hdecay := geometric_cap_decay ρ T K hρ₀ hT
    (logarithmicCap_bounds ρ T hρ₀ hρ₁ hT).1
  have hpow : ρ ^ (K + 1) ≤ 1 / Real.sqrt T := by
    calc
      ρ ^ (K + 1) = ρ ^ K * ρ := pow_succ _ _
      _ ≤ ρ ^ K := by
        simpa using mul_le_mul_of_nonneg_left hρ₁.le (pow_nonneg hρ₀.le K)
      _ ≤ 1 / Real.sqrt T := hdecay
  have hden₀ : 0 < β * (1 - ρ) := mul_pos hβ (sub_pos.mpr hρ₁)
  have hden : 0 < β * ((K : ℝ) + 1) * (1 - ρ) :=
    mul_pos (mul_pos hβ (by positivity)) (sub_pos.mpr hρ₁)
  have hdenle : β * (1 - ρ) ≤ β * ((K : ℝ) + 1) * (1 - ρ) := by
    have hK : (1 : ℝ) ≤ (K : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) K
      linarith
    have h := mul_le_mul_of_nonneg_left hK hβ.le
    have h' := mul_le_mul_of_nonneg_right h (sub_pos.mpr hρ₁).le
    nlinarith
  have hnum : 0 ≤ 1 / Real.sqrt T := by positivity
  change ρ ^ (K + 1) / (β * ((K : ℝ) + 1) * (1 - ρ)) ≤
    1 / (β * (1 - ρ) * Real.sqrt T)
  calc
    _ ≤ (1 / Real.sqrt T) /
        (β * ((K : ℝ) + 1) * (1 - ρ)) :=
      div_le_div_of_nonneg_right hpow hden.le
    _ ≤ (1 / Real.sqrt T) / (β * (1 - ρ)) :=
      div_le_div_of_nonneg_left hnum hden₀ hdenle
    _ = 1 / (β * (1 - ρ) * Real.sqrt T) := by
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]

/-- With a logarithmic cap the finite worst-case payload is bounded by
an explicit `T d (log T + constant)` expression. -/
theorem logarithmicCap_worst_payload
    {T d : ℕ} (ρ : ℝ) (n : Fin T → Fin d → ℕ)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hT : 1 ≤ (T : ℝ)) :
    (∑ t : Fin T, ∑ i : Fin d,
      IndirectMultipliers.cappedProbeCount
        (logarithmicCap ρ (T : ℝ)) (n t i)) ≤
      (T : ℝ) * (d : ℝ) *
        (Real.log (T : ℝ) / (2 * |Real.log ρ|) + 2) := by
  have hbase := capped_worst_case_payload_le
    (logarithmicCap ρ (T : ℝ)) n
  have hK := (logarithmicCap_bounds ρ (T : ℝ) hρ₀ hρ₁ hT).2
  have hTd : 0 ≤ (T : ℝ) * (d : ℝ) := by positivity
  exact hbase.trans (mul_le_mul_of_nonneg_left hK hTd)

/-- A concrete integer horizon of order `ε⁻²`. The constant `C` is supplied
by the convergence bound for the fixed problem. -/
noncomputable def accuracyIterations (C ε : ℝ) : ℕ :=
  ⌈C / ε ^ 2⌉₊ + 1

theorem accuracyIterations_bounds (C ε : ℝ)
    (hC : 0 ≤ C) (_hε : 0 < ε) :
    C / ε ^ 2 ≤ (accuracyIterations C ε : ℝ) ∧
      (accuracyIterations C ε : ℝ) ≤ C / ε ^ 2 + 2 := by
  let x : ℝ := C / ε ^ 2
  have hx : 0 ≤ x := div_nonneg hC (sq_nonneg ε)
  have hlo : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hhi : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  simp only [accuracyIterations, Nat.cast_add, Nat.cast_one]
  change x ≤ (⌈x⌉₊ : ℝ) + 1 ∧ (⌈x⌉₊ : ℝ) + 1 ≤ x + 2
  constructor <;> linarith

theorem accuracy_expected_payload
    {d : ℕ} (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε)
    (B : Fin (accuracyIterations C ε) → Fin d → ℝ)
    (hB : ∀ t i, B t i ≤ Real.exp 1) :
    (∑ t : Fin (accuracyIterations C ε), ∑ i : Fin d, B t i) ≤
      Real.exp 1 * (d : ℝ) * (C / ε ^ 2 + 2) := by
  have hbase := total_expected_payload_le B (Real.exp 1) hB
  have hT := (accuracyIterations_bounds C ε hC hε).2
  have hcoef : 0 ≤ (d : ℝ) * Real.exp 1 := by positivity
  calc
    _ ≤ (accuracyIterations C ε : ℝ) * (d : ℝ) * Real.exp 1 := hbase
    _ = (accuracyIterations C ε : ℝ) * ((d : ℝ) * Real.exp 1) := by ring
    _ ≤ (C / ε ^ 2 + 2) * ((d : ℝ) * Real.exp 1) :=
      mul_le_mul_of_nonneg_right hT hcoef
    _ = Real.exp 1 * (d : ℝ) * (C / ε ^ 2 + 2) := by ring

theorem accuracy_worst_payload
    {d : ℕ} (C ε ρ : ℝ) (hC : 0 ≤ C) (hε : 0 < ε)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (n : Fin (accuracyIterations C ε) → Fin d → ℕ) :
    (∑ t : Fin (accuracyIterations C ε), ∑ i : Fin d,
      IndirectMultipliers.cappedProbeCount
        (logarithmicCap ρ (accuracyIterations C ε : ℝ)) (n t i)) ≤
      (d : ℝ) * (C / ε ^ 2 + 2) *
        (Real.log (C / ε ^ 2 + 2) / (2 * |Real.log ρ|) + 2) := by
  let T := accuracyIterations C ε
  have hTnat : 0 < T := by simp [T, accuracyIterations]
  have hTpos : 0 < (T : ℝ) := Nat.cast_pos.mpr hTnat
  have hTone : 1 ≤ (T : ℝ) := by exact_mod_cast hTnat
  have hTup : (T : ℝ) ≤ C / ε ^ 2 + 2 :=
    (accuracyIterations_bounds C ε hC hε).2
  have hlogρ : Real.log ρ < 0 := Real.log_neg hρ₀ hρ₁
  have hden : 0 < 2 * |Real.log ρ| := by
    have habs : 0 < |Real.log ρ| := abs_pos.mpr (ne_of_lt hlogρ)
    positivity
  have hlog : Real.log (T : ℝ) ≤ Real.log (C / ε ^ 2 + 2) :=
    Real.log_le_log hTpos hTup
  have hcap : Real.log (T : ℝ) / (2 * |Real.log ρ|) + 2 ≤
      Real.log (C / ε ^ 2 + 2) / (2 * |Real.log ρ|) + 2 := by
    gcongr
  have hcapnonneg : 0 ≤ Real.log (T : ℝ) /
      (2 * |Real.log ρ|) + 2 := by
    have := Real.log_nonneg hTone
    positivity
  have hbase := logarithmicCap_worst_payload ρ n hρ₀ hρ₁ hTone
  calc
    _ ≤ (T : ℝ) * (d : ℝ) *
        (Real.log (T : ℝ) / (2 * |Real.log ρ|) + 2) := hbase
    _ ≤ (C / ε ^ 2 + 2) * (d : ℝ) *
        (Real.log (T : ℝ) / (2 * |Real.log ρ|) + 2) := by
      have hcoef : 0 ≤ (d : ℝ) *
          (Real.log (T : ℝ) / (2 * |Real.log ρ|) + 2) := by positivity
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hTup hcoef
    _ ≤ (C / ε ^ 2 + 2) * (d : ℝ) *
        (Real.log (C / ε ^ 2 + 2) / (2 * |Real.log ρ|) + 2) :=
      mul_le_mul_of_nonneg_left hcap (by positivity)
    _ = (d : ℝ) * (C / ε ^ 2 + 2) *
        (Real.log (C / ε ^ 2 + 2) / (2 * |Real.log ρ|) + 2) := by ring

theorem log_accuracy_budget_le (C ε : ℝ)
    (hC : 0 ≤ C) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    Real.log (C / ε ^ 2 + 2) ≤
      Real.log (C + 2) + 2 * Real.log (1 / ε) := by
  have hεsq : ε ^ 2 ≤ 1 := by
    have h := mul_nonneg (sub_nonneg.mpr hε₁)
      (add_nonneg hε₀.le (by norm_num : (0 : ℝ) ≤ 1))
    nlinarith
  have hεsqpos : 0 < ε ^ 2 := sq_pos_of_pos hε₀
  have h2div : (2 : ℝ) ≤ 2 / ε ^ 2 := by
    apply (le_div_iff₀ hεsqpos).2
    nlinarith
  have hmain : C / ε ^ 2 + 2 ≤ (C + 2) / ε ^ 2 := by
    calc
      C / ε ^ 2 + 2 ≤ C / ε ^ 2 + 2 / ε ^ 2 :=
        add_le_add_left h2div _
      _ = (C + 2) / ε ^ 2 := by ring
  have hxpos : 0 < C / ε ^ 2 + 2 := by positivity
  have hlog := Real.log_le_log hxpos hmain
  have heq : Real.log ((C + 2) / ε ^ 2) =
      Real.log (C + 2) + 2 * Real.log (1 / ε) := by
    rw [Real.log_div (by linarith : C + 2 ≠ 0)
      (ne_of_gt hεsqpos), Real.log_pow, one_div, Real.log_inv]
    ring
  rwa [heq] at hlog

/-- Explicit fixed-problem form of the manuscript's worst-case
`O(d ε⁻² log(1/ε))` received-payload statement. -/
theorem accuracy_worst_payload_log
    {d : ℕ} (C ε ρ : ℝ) (hC : 0 ≤ C) (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (n : Fin (accuracyIterations C ε) → Fin d → ℕ) :
    (∑ t : Fin (accuracyIterations C ε), ∑ i : Fin d,
      IndirectMultipliers.cappedProbeCount
        (logarithmicCap ρ (accuracyIterations C ε : ℝ)) (n t i)) ≤
      (d : ℝ) * (C / ε ^ 2 + 2) *
        ((Real.log (C + 2) + 2 * Real.log (1 / ε)) /
          (2 * |Real.log ρ|) + 2) := by
  have hbase := accuracy_worst_payload C ε ρ hC hε₀ hρ₀ hρ₁ n
  have hlog := log_accuracy_budget_le C ε hC hε₀ hε₁
  have hlogρ : Real.log ρ < 0 := Real.log_neg hρ₀ hρ₁
  have hden : 0 < 2 * |Real.log ρ| := by
    have habs : 0 < |Real.log ρ| := abs_pos.mpr (ne_of_lt hlogρ)
    positivity
  have hcap : Real.log (C / ε ^ 2 + 2) /
      (2 * |Real.log ρ|) + 2 ≤
      (Real.log (C + 2) + 2 * Real.log (1 / ε)) /
        (2 * |Real.log ρ|) + 2 := by
    gcongr
  exact hbase.trans (mul_le_mul_of_nonneg_left hcap (by positivity))

end IndirectMultipliers.FeedbackAsymptotic
