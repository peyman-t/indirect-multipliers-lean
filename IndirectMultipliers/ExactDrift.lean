import IndirectMultipliers.ProbeProcessBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Sharp worst-case absolute bias of the capped harmonic decoder under conditional
mark drift. The probe with zero-based index j is probe j + 1 in the paper.
-/

namespace IndirectMultipliers.ExactDrift

open MeasureTheory Filter Topology
open IndirectMultipliers ProbeProcess ProbeProcessBounds ProbeProcessMoments

noncomputable section

/-- The extremal mark probabilities along the all-mark branch. -/
def lowerPath (β v ρ : ℝ) (j : ℕ) : ℝ :=
  max 0 (ρ - β * v * ((j : ℝ) + 1))

/-- The value of the attained worst-case absolute bias. -/
def worstBias (β v Q : ℝ) (K : ℕ) : ℝ :=
  Q - cappedHarmonic β (lowerPath β v (1 - Real.exp (-β * Q))) K

def Admissible (β v ρ p₀ : ℝ) (p : ℕ → ℝ) (K : ℕ) : Prop :=
  ∀ j < K, (0 ≤ p j ∧ p j ≤ ρ) ∧ |p j - p₀| ≤ β * v * ((j : ℝ) + 1)

private lemma lower_admissible {β v ρ : ℝ} (hβ : 0 < β) (hv : 0 ≤ v)
    (hρ : 0 ≤ ρ) (K : ℕ) :
    Admissible β v ρ ρ (lowerPath β v ρ) K := by
  intro j _
  have hd : 0 ≤ β * v * ((j : ℝ) + 1) := by positivity
  have hu : lowerPath β v ρ j ≤ ρ := max_le hρ (sub_le_self _ hd)
  refine ⟨⟨le_max_left _ _, hu⟩, abs_sub_le_iff.mpr ⟨by linarith, ?_⟩⟩
  have hl : ρ - β * v * ((j : ℝ) + 1) ≤ lowerPath β v ρ j := le_max_right _ _
  linarith

private lemma survival_step (p : ℕ → ℝ) (k : ℕ) :
    survival p (k + 1) = survival p k * p k := by
  simp [survival, Finset.prod_range_succ]

private lemma survival_bounds {ρ : ℝ} {p : ℕ → ℝ} {k : ℕ}
    (hρ : 0 ≤ ρ) (hp : ∀ j < k, 0 ≤ p j ∧ p j ≤ ρ) :
    0 ≤ survival p k ∧ survival p k ≤ ρ ^ k := by
  induction k with
  | zero => simp [survival]
  | succ k ih =>
    have hx := ih (fun j hj => hp j (Nat.lt_succ_of_lt hj))
    have hy := hp k (Nat.lt_succ_self _)
    rw [survival_step, pow_succ]
    exact ⟨mul_nonneg hx.1 hy.1, mul_le_mul hx.2 hy.2 hy.1 (pow_nonneg hρ _)⟩

/-- Sharp two-factor comparison. The largest product difference comes from
placing the larger factors at their respective upper endpoints. -/
private lemma mul_diff {A B x y r s ρ t : ℝ} (hA : 0 ≤ A ∧ A ≤ r) (hs : 0 ≤ s)
    (hAB : A - B ≤ r - s) (hsr : s ≤ r)
    (hx : x ≤ ρ) (hy : 0 ≤ y ∧ y ≤ ρ) (ht : t ≤ ρ) (hxy : x - y ≤ ρ - t) :
    A * x - B * y ≤ r * ρ - s * t := by
  have h := mul_le_mul_of_nonneg_right hAB hy.1
  rcases le_total y t with hyt | hty
  · have h₁ := mul_le_mul_of_nonneg_left hxy hA.1
    have h₂ := mul_le_mul_of_nonneg_right hA.2 (sub_nonneg.mpr ht)
    have h₃ := mul_le_mul_of_nonneg_left hyt (sub_nonneg.mpr hsr)
    linarith only [h, h₁, h₂, h₃]
  · have h₁ := mul_le_mul_of_nonneg_left (sub_le_sub_right hx y) hA.1
    have h₂ := mul_le_mul_of_nonneg_right hA.2 (sub_nonneg.mpr hy.2)
    have h₃ := mul_le_mul_of_nonneg_left hty hs
    linarith only [h, h₁, h₂, h₃]

theorem sharp_survival {β v ρ p₀ : ℝ} {p : ℕ → ℝ} {K : ℕ}
    (hβ : 0 < β) (hv : 0 ≤ v) (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ ρ)
    (hp : Admissible β v ρ p₀ p K) {k : ℕ} (hk : k ≤ K) :
    |survival p k - p₀ ^ k| ≤ ρ ^ k - survival (lowerPath β v ρ) k := by
  have hρ := hp₀.1.trans hp₀.2
  induction k with
  | zero => simp [survival]
  | succ k ih =>
    have hk' : k < K := hk
    have hprev := abs_sub_le_iff.mp (ih hk'.le)
    have ha := survival_bounds (k := k) hρ (fun j hj => (hp j (hj.trans hk')).1)
    have hb : 0 ≤ p₀ ^ k ∧ p₀ ^ k ≤ ρ ^ k :=
      ⟨pow_nonneg hp₀.1 _, pow_le_pow_left₀ hp₀.1 hp₀.2 _⟩
    have hl := lower_admissible hβ hv hρ K
    have hs := survival_bounds (k := k) hρ (fun j hj => (hl j (hj.trans hk')).1)
    have ht := (hl k hk').1.2
    obtain ⟨hx, hd⟩ := hp k hk'
    have hy : |p k - p₀| ≤ ρ - lowerPath β v ρ k := by
      apply le_sub_comm.mpr
      exact max_le (sub_nonneg.mpr (abs_sub_le_iff.mpr
        ⟨by linarith [hx.2, hp₀.1], by linarith [hx.1, hp₀.2]⟩))
        (sub_le_sub_left hd _)
    rw [survival_step, survival_step, pow_succ, pow_succ]
    exact abs_sub_le_iff.mpr
      ⟨mul_diff ha hs.1 hprev.1 hs.2 hx.2 hp₀ ht (abs_sub_le_iff.mp hy).1,
       mul_diff hb hs.1 hprev.2 hs.2 hp₀.2 hx ht (abs_sub_le_iff.mp hy).2⟩

private lemma sharp_difference {β v ρ p₀ : ℝ} {p : ℕ → ℝ} {K : ℕ}
    (hβ : 0 < β) (hv : 0 ≤ v) (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ ρ)
    (hp : Admissible β v ρ p₀ p K) :
    |cappedHarmonic β p K - stationaryHarmonic β p₀ K| ≤
      stationaryHarmonic β ρ K - cappedHarmonic β (lowerPath β v ρ) K := by
  unfold cappedHarmonic stationaryHarmonic
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  have hd : 0 < β * ((j : ℝ) + 1) := by positivity
  rw [← sub_div, ← sub_div, abs_div, abs_of_pos hd]
  exact div_le_div_of_nonneg_right
    (sharp_survival hβ hv hp₀ hp (Finset.mem_range.mp hj)) hd.le

/-- The tail discarded at a smaller stationary price is no larger than
the tail at Q. Retaining this exact tail is essential for sharpness. -/
private lemma tail_bound {β ρ p₀ q₀ Q : ℝ} (hβ : 0 < β) (hρ₁ : ρ < 1)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ ρ) (hq : p₀ = 1 - Real.exp (-β * q₀))
    (hQ : ρ = 1 - Real.exp (-β * Q)) (K : ℕ) :
    |stationaryHarmonic β p₀ K - q₀| ≤ Q - stationaryHarmonic β ρ K := by
  have hρ := hp₀.1.trans hp₀.2
  have h₁ := harmonic_hasSum_of_exponential_marking β ρ p₀ q₀ hβ hp₀ hρ₁ hq
  have h₂ := harmonic_hasSum_of_exponential_marking β ρ ρ Q hβ ⟨hρ, le_rfl⟩ hρ₁ hQ
  have e₁ := h₁.summable.sum_add_tsum_nat_add K
  have e₂ := h₂.summable.sum_add_tsum_nat_add K
  rw [h₁.tsum_eq] at e₁
  rw [h₂.tsum_eq] at e₂
  have hu := (summable_nat_add_iff K).mpr h₁.summable
  have hv := (summable_nat_add_iff K).mpr h₂.summable
  unfold stationaryHarmonic
  rw [← e₁, ← e₂, sub_add_cancel_left, add_sub_cancel_left, abs_neg,
    abs_of_nonneg (tsum_nonneg (fun i => by have := hp₀.1; positivity))]
  exact hu.tsum_le_tsum (fun i => div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hp₀.1 hp₀.2 _) (by positivity)) hv

private lemma mark_bounds {β q Q : ℝ} (hβ : 0 < β) (hq : q ∈ Set.Icc 0 Q) :
    0 ≤ 1 - Real.exp (-β * q) ∧ 1 - Real.exp (-β * q) ≤ 1 - Real.exp (-β * Q) :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) hq.1)),
    sub_le_sub_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hq.2 (neg_nonpos.mpr hβ.le))) _⟩

theorem sharp_bias_bound {β v Q q : ℝ} {p : ℕ → ℝ} {K : ℕ}
    (hβ : 0 < β) (hv : 0 ≤ v) (hq : q ∈ Set.Icc 0 Q)
    (hp : Admissible β v (1 - Real.exp (-β * Q)) (1 - Real.exp (-β * q)) p K) :
    |cappedHarmonic β p K - q| ≤ worstBias β v Q K := by
  have hm := mark_bounds hβ hq
  have hd := sharp_difference hβ hv hm hp
  have hρ₁ : 1 - Real.exp (-β * Q) < 1 := sub_lt_self _ (Real.exp_pos _)
  have ht := tail_bound hβ hρ₁ hm (q₀ := q) (Q := Q) rfl rfl K
  unfold worstBias
  exact (abs_sub_le _ (stationaryHarmonic β (1 - Real.exp (-β * q)) K) _).trans
    ((add_le_add hd ht).trans (by linarith))

/-- The endpoint sequence achieves the bound, including when some prefix
has zero probability. -/
theorem lower_path_attains {β v Q : ℝ} (hβ : 0 < β) (hv : 0 ≤ v)
    (hQ : 0 ≤ Q) (K : ℕ) :
    |cappedHarmonic β (lowerPath β v (1 - Real.exp (-β * Q))) K - Q| =
      worstBias β v Q K := by
  have hQQ : Q ∈ Set.Icc 0 Q := ⟨hQ, le_rfl⟩
  have hl := lower_admissible hβ hv (mark_bounds hβ hQQ).1 K
  refine le_antisymm (sharp_bias_bound hβ hv hQQ hl) ?_
  rw [abs_sub_comm]
  exact le_abs_self _

/-- Exact maximum over all admissible conditional mark sequences, for
every finite cap and all nonnegative v and Q. -/
theorem greatest_bias {β v Q : ℝ} (hβ : 0 < β) (hv : 0 ≤ v)
    (hQ : 0 ≤ Q) (K : ℕ) :
    IsGreatest {b : ℝ | ∃ q ∈ Set.Icc 0 Q, ∃ p,
      Admissible β v (1 - Real.exp (-β * Q)) (1 - Real.exp (-β * q)) p K ∧
      |cappedHarmonic β p K - q| = b} (worstBias β v Q K) := by
  have hQQ : Q ∈ Set.Icc 0 Q := ⟨hQ, le_rfl⟩
  refine ⟨⟨Q, hQQ, _, lower_admissible hβ hv (mark_bounds hβ hQQ).1 K,
    lower_path_attains hβ hv hQ K⟩, ?_⟩
  rintro _ ⟨q, hq, p, hp, rfl⟩
  exact sharp_bias_bound hβ hv hq hp

section Process

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Only the hazards of positive-probability prefixes before the cap matter. -/
def ProcessAdmissible (β v ρ p₀ : ℝ) (μ : Measure Ω)
    (mark : ℕ → Ω → Bool) (K : ℕ) : Prop :=
  ∀ j < K, 0 < μ.real (prefixMarks mark j) →
    (0 ≤ conditionalMarkProbability μ mark j ∧ conditionalMarkProbability μ mark j ≤ ρ) ∧
    |conditionalMarkProbability μ mark j - p₀| ≤ β * v * ((j : ℝ) + 1)

/-- The sharp upper bound for the integral of the actual stopped decoder. -/
theorem process_sharp_bias {β v Q q : ℝ} {K : ℕ} (hβ : 0 < β)
    (hv : 0 ≤ v) (hq : q ∈ Set.Icc 0 Q)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (mark : ℕ → Ω → Bool) (hmark : ∀ j, Measurable (mark j))
    (hp : ProcessAdmissible β v (1 - Real.exp (-β * Q)) (1 - Real.exp (-β * q))
      μ mark K) :
    |(∫ ω, processDecoder β mark K ω ∂μ) - q| ≤ worstBias β v Q K := by
  let p := fun j => if 0 < μ.real (prefixMarks mark j) then
    conditionalMarkProbability μ mark j else 1 - Real.exp (-β * q)
  have hcond : ∀ j, 0 < μ.real (prefixMarks mark j) →
      conditionalMarkProbability μ mark j = p j := fun j hj => (if_pos hj).symm
  rw [process_decoder_mean μ mark hmark p hcond β hβ K]
  apply sharp_bias_bound hβ hv hq
  intro j hj
  by_cases hpos : 0 < μ.real (prefixMarks mark j)
  · simpa [p, hpos] using hp j hj hpos
  · simp only [p, if_neg hpos, sub_self, abs_zero]
    exact ⟨mark_bounds hβ hq, by positivity⟩

/-- One uniform draw realizes decreasing nested survival events. The
conditional hazard on a surviving branch is the ratio of their lengths. -/
def uniformLaw : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

instance uniformLaw_prob : IsProbabilityMeasure uniformLaw := by
  constructor
  simp [uniformLaw, Real.volume_Ioc]

def thresholdMark (p : ℕ → ℝ) (j : ℕ) (x : ℝ) : Bool :=
  if x ∈ Set.Ioc 0 (survival p (j+1)) then true else false

theorem thresholdMark_measurable (p : ℕ → ℝ) (j : ℕ) : Measurable (thresholdMark p j) :=
  Measurable.ite (p := fun x : ℝ => x ∈ Set.Ioc 0 (survival p (j+1)))
    measurableSet_Ioc measurable_const measurable_const

private lemma uniform_prefix {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (j : ℕ) : uniformLaw.real (prefixMarks (thresholdMark p) j) = survival p j := by
  have heq : prefixMarks (thresholdMark p) j ∩ Set.Ioc 0 1 = Set.Ioc 0 (survival p j) := by
    induction j with
    | zero => simp [survival]
    | succ j ih =>
      have hnonneg := (survival_bounds (k := j) zero_le_one (fun i _ => hp i)).1
      have hsub : Set.Ioc 0 (survival p (j+1)) ⊆ Set.Ioc 0 (survival p j) := by
        apply Set.Ioc_subset_Ioc le_rfl
        rw [survival_step]
        exact mul_le_of_le_one_right hnonneg (hp j).2
      have hm : {x | thresholdMark p j x = true} = Set.Ioc 0 (survival p (j+1)) := by
        ext x
        simp [thresholdMark]
      rw [prefixMarks_succ, hm, Set.inter_right_comm, ih, Set.inter_eq_right.mpr hsub]
  have hx := (survival_bounds (k := j) zero_le_one (fun i _ => hp i)).1
  rw [uniformLaw, measureReal_restrict_apply
    (prefixMarks_measurable _ (thresholdMark_measurable p) j),
    heq, Real.volume_real_Ioc, sub_zero, max_eq_left hx]

theorem realize_hazards {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (j : ℕ) (hj : 0 < uniformLaw.real (prefixMarks (thresholdMark p) j)) :
    conditionalMarkProbability uniformLaw (thresholdMark p) j = p j := by
  rw [conditionalMarkProbability, div_eq_iff hj.ne', uniform_prefix hp,
    uniform_prefix hp, survival_step, mul_comm]

/-- The extremal bias is realized by a probability law and measurable
binary probes satisfying the conditional assumptions of the theorem. -/
theorem process_attainment {β v Q : ℝ} (hβ : 0 < β) (hv : 0 ≤ v)
    (hQ : 0 ≤ Q) (K : ℕ) :
    ∃ mark : ℕ → ℝ → Bool, (∀ j, Measurable (mark j)) ∧
      ProcessAdmissible β v (1 - Real.exp (-β * Q)) (1 - Real.exp (-β * Q))
        uniformLaw mark K ∧
      |(∫ ω, processDecoder β mark K ω ∂uniformLaw) - Q| = worstBias β v Q K := by
  have hQQ : Q ∈ Set.Icc 0 Q := ⟨hQ, le_rfl⟩
  have hρ := (mark_bounds hβ hQQ).1
  let p := lowerPath β v (1 - Real.exp (-β * Q))
  have hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := by
    intro j
    obtain ⟨⟨h₁, h₂⟩, _⟩ := lower_admissible hβ hv hρ (j+1) j (Nat.lt_succ_self _)
    exact ⟨h₁, h₂.trans (sub_le_self _ (Real.exp_pos _).le)⟩
  refine ⟨thresholdMark p, thresholdMark_measurable p, ?_, ?_⟩
  · intro j hj hpos
    rw [realize_hazards hp j hpos]
    exact lower_admissible hβ hv hρ K j hj
  · rw [process_decoder_mean uniformLaw _ (thresholdMark_measurable p) p
      (realize_hazards hp) β hβ K]
    exact lower_path_attains hβ hv hQ K

end Process

section Derivative

private lemma lower_path_zero {ρ : ℝ} (hρ : 0 < ρ) (β : ℝ) (k : ℕ) :
    survival (lowerPath β 0 ρ) k = ρ ^ k := by
  simp [survival, lowerPath, max_eq_right hρ.le]

private lemma lower_path_derivative {ρ : ℝ} (hρ : 0 < ρ) (β : ℝ) (j : ℕ) :
    HasDerivAt (fun v => lowerPath β v ρ j) (-β * ((j : ℝ) + 1)) 0 := by
  have hd := ((((hasDerivAt_id' (0 : ℝ)).const_mul β).mul_const
    ((j : ℝ) + 1)).const_sub ρ)
  have hpos : 0 < ρ - β * 0 * ((j : ℝ) + 1) := by simpa
  have he := hd.continuousAt.eventually (lt_mem_nhds hpos)
  simp only [mul_one, ← neg_mul] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [he] with v hv
  exact max_eq_right (le_of_lt hv)

private lemma survival_derivative {ρ : ℝ} (hρ : 0 < ρ) (β : ℝ) (k : ℕ) :
    HasDerivAt (fun v => survival (lowerPath β v ρ) (k+1))
      (-β * ρ ^ k * (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2)) 0 := by
  induction k with
  | zero =>
    simpa [survival] using lower_path_derivative hρ β 0
  | succ k ih =>
    have hd := ih.mul (lower_path_derivative hρ β (k+1))
    simp only [show ∀ v, survival (lowerPath β v ρ) (k.succ + 1) =
      survival (lowerPath β v ρ) k.succ * lowerPath β v ρ k.succ
      from fun v => survival_step _ _]
    simp only [lower_path_zero hρ, show lowerPath β 0 ρ (k+1) = ρ by
      simp [lowerPath, max_eq_right hρ.le]] at hd
    convert hd using 1
    push_cast
    rw [pow_succ]
    ring

private lemma capped_derivative {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (K : ℕ) :
    HasDerivAt (fun v => cappedHarmonic β (lowerPath β v ρ) K)
      (-(driftSeries ρ K / 2)) 0 := by
  induction K with
  | zero => simpa [cappedHarmonic, driftSeries] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | succ K ih =>
    have hd := ih.add ((survival_derivative hρ β K).div_const (β * ((K : ℝ) + 1)))
    have hx : ∀ v, cappedHarmonic β (lowerPath β v ρ) (K + 1) =
        cappedHarmonic β (lowerPath β v ρ) K +
        survival (lowerPath β v ρ) (K+1) / (β * ((K : ℝ) + 1)) :=
      fun _ => Finset.sum_range_succ _ _
    simp only [hx]
    convert hd using 1
    rw [show driftSeries ρ (K + 1) = driftSeries ρ K + ρ ^ K * ((K : ℝ) + 2)
      from Finset.sum_range_succ _ _]
    have hK : (K : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- The exact envelope has the finite slope in the paper at zero drift.
Only the nonnegative side is used in the probabilistic model. -/
theorem worst_bias_derivative {β Q : ℝ} (hβ : 0 < β) (hQ : 0 < Q) (K : ℕ) :
    HasDerivAt (fun v => worstBias β v Q K)
      (driftSeries (1 - Real.exp (-β * Q)) K / 2) 0 := by
  have hρ : 0 < 1 - Real.exp (-β * Q) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) hQ))
  simpa only [worstBias, neg_neg] using (capped_derivative hρ hβ K).const_sub Q

end Derivative

end

end IndirectMultipliers.ExactDrift
