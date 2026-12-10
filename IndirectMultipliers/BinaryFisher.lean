import IndirectMultipliers.BinaryStatistics
import IndirectMultipliers.AdaptiveBinary
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp

/-!
The binary channel's one-probe Fisher information. This gives the actual
derivative of the OR marking law, not only the rational simplification of its
information formula.
-/

namespace IndirectMultipliers.BinaryFisher

open IndirectMultipliers.AdaptiveBinary

theorem markProb_hasDerivAt (β q : ℝ) :
    HasDerivAt (fun x => markProb β x) (β * Real.exp (-β * q)) q := by
  have hinner : HasDerivAt (fun x : ℝ => -β * x) (-β) q := by
    convert (hasDerivAt_id q).const_mul (-β) using 1; ring
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-β * x))
      (Real.exp (-β * q) * (-β)) q :=
    (Real.hasDerivAt_exp (-β * q)).comp q hinner
  convert (hasDerivAt_const q (1 : ℝ)).sub hexp using 1; ring

noncomputable def fisherInformation (β q : ℝ) : ℝ :=
  (β * Real.exp (-β * q)) ^ 2 /
    (markProb β q * (1 - markProb β q))

theorem fisher_information_eq (β q : ℝ) (hβ : 0 < β) (hq : 0 < q) :
    fisherInformation β q = β ^ 2 / (Real.exp (β * q) - 1) := by
  have ht : 0 < β * q := mul_pos hβ hq
  have hE : 1 < Real.exp (β * q) := Real.one_lt_exp_iff.mpr ht
  have he : Real.exp (-β * q) = 1 / Real.exp (β * q) := by
    rw [show -β * q = -(β * q) by ring, Real.exp_neg]
    ring
  unfold fisherInformation markProb
  rw [he]
  convert BinaryStatistics.fisher_information_rational_identity β
    (Real.exp (β * q)) hE using 1; ring

/-- The equation for a positive stationary scale is `criticalRatio t = 1`. -/
noncomputable def criticalRatio (t : ℝ) : ℝ :=
  2 * (1 - Real.exp (-t)) / t

theorem criticalRatio_hasDerivAt (t : ℝ) (ht : 0 < t) :
    HasDerivAt criticalRatio
      (2 * ((t + 1) * Real.exp (-t) - 1) / t ^ 2) t := by
  have hinner : HasDerivAt (fun x : ℝ => -x) (-1) t := by
    simpa using (hasDerivAt_id t).neg
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x))
      (-Real.exp (-t)) t := by
    convert (Real.hasDerivAt_exp (-t)).comp t hinner using 1; ring
  have hnum : HasDerivAt (fun x : ℝ => 2 * (1 - Real.exp (-x)))
      (2 * Real.exp (-t)) t := by
    convert ((hasDerivAt_const t (1 : ℝ)).sub hexp).const_mul 2 using 1; ring
  have hdiv := hnum.div (hasDerivAt_id t) (ne_of_gt ht)
  convert hdiv using 1
  field_simp
  ring

theorem criticalRatio_deriv_neg (t : ℝ) (ht : 0 < t) :
    deriv criticalRatio t < 0 := by
  rw [(criticalRatio_hasDerivAt t ht).deriv]
  have he : (t + 1) < Real.exp t := Real.add_one_lt_exp (ne_of_gt ht)
  have heprod : Real.exp t * Real.exp (-t) = 1 := by
    rw [Real.exp_neg]
    exact mul_inv_cancel₀ (Real.exp_ne_zero t)
  have hmul := mul_lt_mul_of_pos_right he (Real.exp_pos (-t))
  have hneg : (t + 1) * Real.exp (-t) - 1 < 0 := by
    nlinarith
  have hden : 0 < t ^ 2 := sq_pos_of_pos ht
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hneg) hden

theorem criticalRatio_strictAntiOn : StrictAntiOn criticalRatio (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro t ht
    exact (criticalRatio_hasDerivAt t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [isOpen_Ioi.interior_eq] at ht
    exact criticalRatio_deriv_neg t ht

theorem criticalRatio_one_gt : (1 : ℝ) < criticalRatio 1 := by
  have he : (2 : ℝ) < Real.exp 1 := by
    nlinarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hratio : 1 / Real.exp 1 < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) he
  simp only [criticalRatio, div_one, Real.exp_neg] at ⊢
  simp only [one_div] at hratio
  linarith

theorem criticalRatio_two_lt : criticalRatio 2 < (1 : ℝ) := by
  have he : 0 < Real.exp (-2) := Real.exp_pos _
  norm_num [criticalRatio]
  linarith

theorem exists_unique_positive_critical_scale :
    ∃ t : ℝ, 0 < t ∧ criticalRatio t = 1 ∧
      ∀ s : ℝ, 0 < s → criticalRatio s = 1 → s = t := by
  have hcont : ContinuousOn criticalRatio (Set.Icc (1 : ℝ) 2) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    exact (criticalRatio_hasDerivAt t htpos).continuousAt.continuousWithinAt
  have hmem : (1 : ℝ) ∈ Set.Icc (criticalRatio 2) (criticalRatio 1) :=
    ⟨criticalRatio_two_lt.le, criticalRatio_one_gt.le⟩
  obtain ⟨t, ht12, hroot⟩ :=
    (intermediate_value_Icc' (show (1 : ℝ) ≤ 2 by norm_num) hcont) hmem
  refine ⟨t, lt_of_lt_of_le (by norm_num) ht12.1, hroot, ?_⟩
  intro s hs hsroot
  rcases lt_trichotomy s t with hlt | heq | hgt
  · have hanti := criticalRatio_strictAntiOn hs
      (lt_of_lt_of_le (by norm_num) ht12.1) hlt
    linarith
  · exact heq
  · have hanti := criticalRatio_strictAntiOn
      (lt_of_lt_of_le (by norm_num) ht12.1) hs hgt
    linarith

/-- Per-probe information multiplied by `q²`, in the scale `t = βq`. -/
noncomputable def normalizedInformation (t : ℝ) : ℝ :=
  t ^ 2 / (Real.exp t - 1)

theorem normalizedInformation_hasDerivAt (t : ℝ) (ht : 0 < t) :
    HasDerivAt normalizedInformation
      ((2 * t * (Real.exp t - 1) - t ^ 2 * Real.exp t) /
        (Real.exp t - 1) ^ 2) t := by
  have hden : Real.exp t - 1 ≠ 0 := by
    have he : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    linarith
  have hnum : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    simpa [id_eq, mul_comm] using (hasDerivAt_id t).pow 2
  have hdenDeriv : HasDerivAt (fun x : ℝ => Real.exp x - 1)
      (Real.exp t) t := by
    simpa using (Real.hasDerivAt_exp t).sub_const 1
  convert hnum.div hdenDeriv hden using 1

theorem normalizedInformation_deriv_sign_factor (t : ℝ) (ht : 0 < t) :
    deriv normalizedInformation t =
      t ^ 2 * Real.exp t * (criticalRatio t - 1) /
        (Real.exp t - 1) ^ 2 := by
  rw [(normalizedInformation_hasDerivAt t ht).deriv]
  have he : Real.exp t ≠ 0 := Real.exp_ne_zero t
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hnum :
      2 * t * (Real.exp t - 1) - t ^ 2 * Real.exp t =
        t ^ 2 * Real.exp t * (criticalRatio t - 1) := by
    unfold criticalRatio
    rw [Real.exp_neg]
    field_simp [ht0, he]
    ring
  rw [hnum]

theorem normalizedInformation_deriv_pos_of_ratio_gt (t : ℝ)
    (ht : 0 < t) (hratio : 1 < criticalRatio t) :
    0 < deriv normalizedInformation t := by
  rw [normalizedInformation_deriv_sign_factor t ht]
  have hnum : 0 < t ^ 2 * Real.exp t * (criticalRatio t - 1) := by
    exact mul_pos (mul_pos (sq_pos_of_pos ht) (Real.exp_pos t))
      (sub_pos.mpr hratio)
  have hden : 0 < (Real.exp t - 1) ^ 2 := by
    have he : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    exact sq_pos_of_pos (sub_pos.mpr he)
  exact div_pos hnum hden

theorem normalizedInformation_deriv_neg_of_ratio_lt (t : ℝ)
    (ht : 0 < t) (hratio : criticalRatio t < 1) :
    deriv normalizedInformation t < 0 := by
  rw [normalizedInformation_deriv_sign_factor t ht]
  have hnum : t ^ 2 * Real.exp t * (criticalRatio t - 1) < 0 := by
    have hcoef : 0 < t ^ 2 * Real.exp t := by positivity
    nlinarith [mul_neg_of_pos_of_neg hcoef (sub_neg.mpr hratio)]
  have hden : 0 < (Real.exp t - 1) ^ 2 := by
    have he : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    exact sq_pos_of_pos (sub_pos.mpr he)
  exact div_neg_of_neg_of_pos hnum hden

theorem normalizedInformation_strictMonoOn_before (tstar : ℝ)
    (hstar : 0 < tstar) (hroot : criticalRatio tstar = 1) :
    StrictMonoOn normalizedInformation (Set.Ioc 0 tstar) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc 0 tstar)
  · intro t ht
    exact (normalizedInformation_hasDerivAt t ht.1).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioc] at ht
    have hratio : 1 < criticalRatio t := by
      have hanti := criticalRatio_strictAntiOn ht.1 hstar ht.2
      rw [hroot] at hanti
      exact hanti
    exact normalizedInformation_deriv_pos_of_ratio_gt t ht.1 hratio

theorem normalizedInformation_strictAntiOn_after (tstar : ℝ)
    (hstar : 0 < tstar) (hroot : criticalRatio tstar = 1) :
    StrictAntiOn normalizedInformation (Set.Ici tstar) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici tstar)
  · intro t ht
    exact (normalizedInformation_hasDerivAt t (lt_of_lt_of_le hstar ht)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have htpos : 0 < t := lt_trans hstar ht
    have hratio : criticalRatio t < 1 := by
      have hanti := criticalRatio_strictAntiOn hstar htpos ht
      rw [hroot] at hanti
      exact hanti
    exact normalizedInformation_deriv_neg_of_ratio_lt t htpos hratio

/-- The unique positive critical scale is the global maximum of per-probe
Fisher information after normalizing by the unknown price squared. -/
theorem normalizedInformation_max_at_critical (tstar : ℝ)
    (hstar : 0 < tstar) (hroot : criticalRatio tstar = 1)
    (t : ℝ) (ht : 0 < t) :
    normalizedInformation t ≤ normalizedInformation tstar := by
  rcases lt_trichotomy t tstar with hlt | heq | hgt
  · exact (normalizedInformation_strictMonoOn_before tstar hstar hroot
      ⟨ht, le_of_lt hlt⟩ ⟨hstar, le_refl tstar⟩ hlt).le
  · exact heq ▸ le_refl _
  · exact (normalizedInformation_strictAntiOn_after tstar hstar hroot
      (le_refl tstar) (le_of_lt hgt) hgt).le

theorem price_sq_mul_fisher_eq (β q : ℝ) (hβ : 0 < β) (hq : 0 < q) :
    q ^ 2 * fisherInformation β q = normalizedInformation (β * q) := by
  rw [fisher_information_eq β q hβ hq]
  unfold normalizedInformation
  ring

/-- For every known positive price, the root of the stationary equation
gives the globally information-maximizing probe scale `β = tstar / q`. -/
theorem fisher_information_max_at_scale (tstar q β : ℝ)
    (hstar : 0 < tstar) (hroot : criticalRatio tstar = 1)
    (hq : 0 < q) (hβ : 0 < β) :
    fisherInformation β q ≤ fisherInformation (tstar / q) q := by
  have hβstar : 0 < tstar / q := div_pos hstar hq
  have hscale : (tstar / q) * q = tstar := div_mul_cancel₀ tstar (ne_of_gt hq)
  have hmax := normalizedInformation_max_at_critical tstar hstar hroot
    (β * q) (mul_pos hβ hq)
  rw [← price_sq_mul_fisher_eq β q hβ hq,
    ← hscale, ← price_sq_mul_fisher_eq (tstar / q) q hβstar hq] at hmax
  exact (mul_le_mul_left (sq_pos_of_pos hq)).mp hmax

/-- Keeping the marking probability fixed as the number of equal resource
prices grows gives an inverse-square Fisher-information scale for the
absolute aggregate price. -/
theorem information_inverse_resource_scaling (M c w : ℝ)
    (hM : 0 < M) (hc : 0 < c) (hw : 0 < w) :
    fisherInformation (c / M) (M * w) =
      (c ^ 2 / (Real.exp (c * w) - 1)) / M ^ 2 := by
  have hβ : 0 < c / M := div_pos hc hM
  have hq : 0 < M * w := mul_pos hM hw
  rw [fisher_information_eq (c / M) (M * w) hβ hq]
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hscale : (c / M) * (M * w) = c * w := by field_simp; ring
  rw [hscale]
  ring

end IndirectMultipliers.BinaryFisher
