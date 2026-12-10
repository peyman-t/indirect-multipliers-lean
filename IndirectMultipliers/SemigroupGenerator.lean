import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
The analytic core of the time-average argument for continuous convolution
semigroups.  The theorem below isolates the two hypotheses still needed to
apply it to finite monoid laws: the integrated semigroup identity and an
invertible time average.
-/

namespace IndirectMultipliers

open Filter
open scoped Topology

section AverageGenerator

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem right_derivative_of_invertible_average
    (μ I : ℝ → A) (h : ℝ)
    (hI0 : I 0 = 0)
    (hI_deriv_zero : HasDerivAt I (1 : A) 0)
    (hI_deriv_h : HasDerivAt I (μ h) h)
    (hunit : IsUnit (I h))
    (hidentity : ∀ t : ℝ, 0 < t →
      (μ t - 1) * I h = I (h + t) - I t - I h) :
    ∃ G : A, Tendsto (fun t : ℝ => t⁻¹ • (μ t - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 G) := by
  let G : A := (μ h - 1) * (↑(hunit.unit⁻¹) : A)
  refine ⟨G, ?_⟩
  have hh := hI_deriv_h.tendsto_slope_zero_right
  have hz := hI_deriv_zero.tendsto_slope_zero_right
  have hdiff : Tendsto
      (fun t : ℝ => t⁻¹ • (I (h + t) - I t - I h))
      (𝓝[>] (0 : ℝ)) (𝓝 (μ h - 1)) := by
    convert hh.sub hz using 1
    · funext t
      simp only [hI0, zero_add, sub_zero, smul_sub]
      abel
  have hevent :
      (fun t : ℝ => t⁻¹ • (I (h + t) - I t - I h)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun t : ℝ => t⁻¹ • ((μ t - 1) * I h)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hidentity t ht]
  have hmul : Tendsto
      (fun t : ℝ => (t⁻¹ • ((μ t - 1) * I h)) * (↑(hunit.unit⁻¹) : A))
      (𝓝[>] (0 : ℝ)) (𝓝 G) :=
    (hdiff.congr' hevent).mul_const _
  convert hmul using 1
  funext t
  rw [smul_mul_assoc, mul_assoc, hunit.mul_val_inv, mul_one]

noncomputable def integratedFamily (μ : ℝ → A) (t : ℝ) : A :=
  ∫ s in (0 : ℝ)..t, μ s

omit [CompleteSpace A] in
theorem integratedFamily_zero (μ : ℝ → A) : integratedFamily μ 0 = 0 := by
  simp [integratedFamily]

theorem integratedFamily_hasDerivAt (μ : ℝ → A)
    (hcont : Continuous μ) (t : ℝ) :
    HasDerivAt (integratedFamily μ) (μ t) t := by
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter
    hcont.continuousAt

theorem exists_unit_integratedFamily
    (μ : ℝ → A) (hcont : Continuous μ) (hzero : μ 0 = 1) :
    ∃ h : ℝ, 0 < h ∧ IsUnit (integratedFamily μ h) := by
  have haverage : Tendsto
      (fun t : ℝ => t⁻¹ • integratedFamily μ t)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : A)) := by
    simpa only [zero_add, integratedFamily_zero, sub_zero, hzero] using
      (integratedFamily_hasDerivAt μ hcont 0).tendsto_slope_zero_right
  have hunit_event : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      IsUnit (t⁻¹ • integratedFamily μ t) :=
    haverage.eventually (Units.isOpen.mem_nhds isUnit_one)
  have hpos_event : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t :=
    self_mem_nhdsWithin
  obtain ⟨h, hh, hu⟩ := (hpos_event.and hunit_event).exists
  refine ⟨h, hh, ?_⟩
  have hs : IsUnit h := isUnit_iff_ne_zero.mpr hh.ne'
  have hu' : IsUnit (h • (h⁻¹ • integratedFamily μ h)) := by
    simpa [hs.unit_spec] using (IsUnit.smul hs.unit hu)
  simpa [smul_smul, hh.ne'] using hu'

noncomputable def leftMulCLM (a : A) : A →L[ℝ] A :=
  (LinearMap.mulLeft ℝ a).mkContinuous ‖a‖ (fun x => by
    simpa only [LinearMap.mulLeft_apply] using norm_mul_le a x)

theorem integrated_semigroup_identity
    (μ : ℝ → A) (hcont : Continuous μ)
    (hsemigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      μ (s + t) = μ s * μ t)
    (h : ℝ) (hh : 0 < h) (t : ℝ) (ht : 0 < t) :
    (μ t - 1) * integratedFamily μ h =
      integratedFamily μ (h + t) - integratedFamily μ t -
        integratedFamily μ h := by
  have hint : IntervalIntegrable μ MeasureTheory.volume 0 h :=
    hcont.intervalIntegrable 0 h
  have hmul : μ t * integratedFamily μ h =
      ∫ s in (0 : ℝ)..h, μ t * μ s := by
    simpa only [integratedFamily, leftMulCLM,
      LinearMap.mulLeft_apply] using
      ((leftMulCLM (μ t)).intervalIntegral_comp_comm hint).symm
  have hsem : (∫ s in (0 : ℝ)..h, μ t * μ s) =
      ∫ s in (0 : ℝ)..h, μ (s + t) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : 0 ≤ s := by
      have hsI : s ∈ Set.Icc (0 : ℝ) h := by
        simpa [Set.uIcc_of_le hh.le] using hs
      exact hsI.1
    change μ t * μ s = μ (s + t)
    calc
      μ t * μ s = μ (t + s) := (hsemigroup t s ht.le hs').symm
      _ = μ (s + t) := by rw [add_comm]
  have hshift : (∫ s in (0 : ℝ)..h, μ (s + t)) =
      ∫ s in t..h + t, μ s := by
    simpa only [zero_add] using
      (intervalIntegral.integral_comp_add_right μ t
        (a := 0) (b := h))
  have hsplit : integratedFamily μ t +
      (∫ s in t..h + t, μ s) = integratedFamily μ (h + t) := by
    simpa only [integratedFamily] using
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 t)
        (hcont.intervalIntegrable t (h + t)))
  rw [sub_mul, one_mul, hmul, hsem, hshift]
  rw [← hsplit]
  abel

theorem right_derivative_of_continuous_unit_average
    (μ : ℝ → A) (hcont : Continuous μ) (h : ℝ)
    (hzero : μ 0 = 1)
    (hunit : IsUnit (integratedFamily μ h))
    (hidentity : ∀ t : ℝ, 0 < t →
      (μ t - 1) * integratedFamily μ h =
        integratedFamily μ (h + t) - integratedFamily μ t -
          integratedFamily μ h) :
    ∃ G : A, Tendsto (fun t : ℝ => t⁻¹ • (μ t - μ 0))
      (𝓝[>] (0 : ℝ)) (𝓝 G) := by
  rw [hzero]
  exact right_derivative_of_invertible_average μ (integratedFamily μ) h
    (integratedFamily_zero μ)
    (by simpa [hzero] using integratedFamily_hasDerivAt μ hcont 0)
    (integratedFamily_hasDerivAt μ hcont h)
    hunit hidentity

theorem continuous_semigroup_has_right_generator
    (μ : ℝ → A) (hcont : Continuous μ)
    (hzero : μ 0 = 1)
    (hsemigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      μ (s + t) = μ s * μ t) :
    ∃ G : A, Tendsto (fun t : ℝ => t⁻¹ • (μ t - μ 0))
      (𝓝[>] (0 : ℝ)) (𝓝 G) := by
  obtain ⟨h, hh, hunit⟩ := exists_unit_integratedFamily μ hcont hzero
  exact right_derivative_of_continuous_unit_average μ hcont h hzero hunit
    (fun t ht => integrated_semigroup_identity μ hcont hsemigroup h hh t ht)

theorem continuousOn_semigroup_has_right_generator
    (μ : ℝ → A) (hcont : ContinuousOn μ (Set.Ici 0))
    (hzero : μ 0 = 1)
    (hsemigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      μ (s + t) = μ s * μ t) :
    ∃ G : A, Tendsto (fun t : ℝ => t⁻¹ • (μ t - μ 0))
      (𝓝[>] (0 : ℝ)) (𝓝 G) := by
  let μext : ℝ → A := fun t => μ (max t 0)
  have hmax : Continuous (fun t : ℝ => max t 0) :=
    continuous_id.max continuous_const
  have hcont_ext : Continuous μext := by
    exact hcont.comp_continuous hmax (fun t => le_max_right t 0)
  have hzero_ext : μext 0 = 1 := by simpa [μext] using hzero
  have hsem_ext : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      μext (s + t) = μext s * μext t := by
    intro s t hs ht
    change μ (max (s + t) 0) = μ (max s 0) * μ (max t 0)
    rw [max_eq_left (add_nonneg hs ht), max_eq_left hs, max_eq_left ht]
    exact hsemigroup s t hs ht
  obtain ⟨G, hG⟩ := continuous_semigroup_has_right_generator
    μext hcont_ext hzero_ext hsem_ext
  refine ⟨G, hG.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 ≤ t := le_of_lt (show 0 < t from ht)
  simp only [μext, max_eq_left ht', max_self]

omit [CompleteSpace A] in
theorem semigroup_right_slope
    (μ : ℝ → A) (hzero : μ 0 = 1)
    (hsemigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      μ (s + t) = μ s * μ t)
    (G : A)
    (hG : Tendsto (fun h : ℝ => h⁻¹ • (μ h - μ 0))
      (𝓝[>] (0 : ℝ)) (𝓝 G))
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun h : ℝ => h⁻¹ • (μ (t + h) - μ t))
      (𝓝[>] (0 : ℝ)) (𝓝 (μ t * G)) := by
  have hG' : Tendsto (fun h : ℝ => h⁻¹ • (μ h - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 G) := by simpa only [hzero] using hG
  have hlim : Tendsto
      (fun h : ℝ => μ t * (h⁻¹ • (μ h - 1)))
      (𝓝[>] (0 : ℝ)) (𝓝 (μ t * G)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => μ t) _ _).mul hG'
  have hevent :
      (fun h : ℝ => μ t * (h⁻¹ • (μ h - 1))) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun h : ℝ => h⁻¹ • (μ (t + h) - μ t)) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [hsemigroup t h ht hh.le]
    simp only [mul_sub, mul_one, mul_smul_comm]
  exact hlim.congr' hevent

omit [CompleteSpace A] in
theorem semigroup_left_difference
    (μ : ℝ → A) (hcont : Continuous μ) (hzero : μ 0 = 1)
    (hsemigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      μ (s + t) = μ s * μ t)
    (G : A)
    (hG : Tendsto (fun h : ℝ => h⁻¹ • (μ h - μ 0))
      (𝓝[>] (0 : ℝ)) (𝓝 G))
    (t : ℝ) (ht : 0 < t) :
    Tendsto (fun h : ℝ => h⁻¹ • (μ t - μ (t - h)))
      (𝓝[>] (0 : ℝ)) (𝓝 (μ t * G)) := by
  have hG' : Tendsto (fun h : ℝ => h⁻¹ • (μ h - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 G) := by simpa only [hzero] using hG
  have harg : Tendsto (fun h : ℝ => t - h)
      (𝓝[>] (0 : ℝ)) (𝓝 t) := by
    have hi : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => t) _ _).sub hi
  have hμarg : Tendsto (fun h : ℝ => μ (t - h))
      (𝓝[>] (0 : ℝ)) (𝓝 (μ t)) :=
    hcont.continuousAt.tendsto.comp harg
  have hlim : Tendsto
      (fun h : ℝ => μ (t - h) * (h⁻¹ • (μ h - 1)))
      (𝓝[>] (0 : ℝ)) (𝓝 (μ t * G)) := hμarg.mul hG'
  have hevent :
      (fun h : ℝ => μ (t - h) * (h⁻¹ • (μ h - 1))) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun h : ℝ => h⁻¹ • (μ t - μ (t - h))) := by
    have hsmall : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h < t :=
      (show ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), h < t from Iio_mem_nhds ht).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hsmall] with h hh hlt
    have hth : 0 ≤ t - h := sub_nonneg.mpr hlt.le
    have hsem : μ t = μ (t - h) * μ h := by
      convert hsemigroup (t - h) h hth hh.le using 1
      ring
    rw [hsem]
    simp only [mul_sub, mul_one, mul_smul_comm]
  exact hlim.congr' hevent

omit [CompleteSpace A] in
theorem semigroup_hasDerivAt_pos
    (μ : ℝ → A) (hcont : Continuous μ) (hzero : μ 0 = 1)
    (hsemigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      μ (s + t) = μ s * μ t)
    (G : A)
    (hG : Tendsto (fun h : ℝ => h⁻¹ • (μ h - μ 0))
      (𝓝[>] (0 : ℝ)) (𝓝 G))
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt μ (μ t * G) t := by
  have hright := semigroup_right_slope μ hzero hsemigroup G hG t ht.le
  have hleft_pos := semigroup_left_difference μ hcont hzero
    hsemigroup G hG t ht
  have hleft : Tendsto
      (fun h : ℝ => h⁻¹ • (μ (t + h) - μ t))
      (𝓝[<] (0 : ℝ)) (𝓝 (μ t * G)) := by
    have hneg : Tendsto (fun h : ℝ => -h)
        (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      simpa only [neg_zero] using (tendsto_neg_nhdsLT (a := (0 : ℝ)))
    have h := hleft_pos.comp hneg
    have h' : Tendsto
        (fun u : ℝ => (-u)⁻¹ • (μ t - μ (t - (-u))))
        (𝓝[<] (0 : ℝ)) (𝓝 (μ t * G)) := by
      simpa only [Function.comp_def] using h
    have hpoint (u : ℝ) :
        (-u)⁻¹ • (μ t - μ (t - (-u))) =
          u⁻¹ • (μ (t + u) - μ t) := by
      simp only [sub_neg_eq_add, inv_neg, neg_smul, neg_sub]
      simp only [smul_sub]
      abel
    exact h'.congr' (Filter.Eventually.of_forall hpoint)
  rw [hasDerivAt_iff_tendsto_slope_zero, ← nhdsLT_sup_nhdsGT, tendsto_sup]
  exact ⟨hleft, hright⟩

omit [CompleteSpace A] in
theorem right_slope_hasDerivWithinAt_zero
    (μ : ℝ → A) (G : A)
    (hG : Tendsto (fun h : ℝ => h⁻¹ • (μ h - μ 0))
      (𝓝[>] (0 : ℝ)) (𝓝 G)) :
    HasDerivWithinAt μ G (Set.Ici (0 : ℝ)) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hs : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext x
    simp [lt_iff_le_and_ne, ne_comm]
  rw [hs]
  have heq : (slope μ 0) =
      (fun h : ℝ => h⁻¹ • (μ h - μ 0)) := by
    funext h
    simp only [slope_def_module, sub_zero]
  rw [heq]
  exact hG

theorem semigroup_exp_of_generator
    (μ : ℝ → A) (hcont : Continuous μ) (hzero : μ 0 = 1)
    (hsemigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      μ (s + t) = μ s * μ t)
    (G : A)
    (hG : Tendsto (fun h : ℝ => h⁻¹ • (μ h - μ 0))
      (𝓝[>] (0 : ℝ)) (𝓝 G))
    (t : ℝ) (ht : 0 ≤ t) :
    μ t = NormedSpace.exp ℝ (t • G) := by
  let e : ℝ → A := fun u => NormedSpace.exp ℝ (u • (-G))
  let f : ℝ → A := fun u => μ u * e u
  have hederiv (u : ℝ) : HasDerivAt e ((-G) * e u) u := by
    exact hasDerivAt_exp_smul_const' (-G) u
  have hμderiv (u : ℝ) (hu : u ∈ Set.Ici (0 : ℝ)) :
      HasDerivWithinAt μ (μ u * G) (Set.Ici (0 : ℝ)) u := by
    by_cases huz : u = 0
    · subst u
      simpa only [hzero, one_mul] using
        right_slope_hasDerivWithinAt_zero μ G hG
    · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm huz)
      exact (semigroup_hasDerivAt_pos μ hcont hzero
        hsemigroup G hG u hup).hasDerivWithinAt
  have hfderiv (u : ℝ) (hu : u ∈ Set.Ici (0 : ℝ)) :
      HasDerivWithinAt f 0 (Set.Ici (0 : ℝ)) u := by
    have hprod := (hμderiv u hu).mul (hederiv u).hasDerivWithinAt
    convert hprod using 1
    simp [e, mul_assoc]
  have hfdiff : DifferentiableOn ℝ f (Set.Ici (0 : ℝ)) := by
    intro u hu
    exact (hfderiv u hu).differentiableWithinAt
  have hfzero (u : ℝ) (hu : u ∈ Set.Ici (0 : ℝ)) :
      fderivWithin ℝ f (Set.Ici (0 : ℝ)) u = 0 := by
    rw [(hfderiv u hu).hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Ici 0 u hu)]
    ext
    simp
  have hconst : f 0 = f t :=
    (convex_Ici 0).is_const_of_fderivWithin_eq_zero hfdiff hfzero
      (Set.left_mem_Ici) ht
  have hvalue : μ t * e t = 1 := by
    simpa [f, e, hzero, NormedSpace.exp_zero] using hconst.symm
  have hcancel : e t * NormedSpace.exp ℝ (t • G) = 1 := by
    change NormedSpace.exp ℝ (t • (-G)) * NormedSpace.exp ℝ (t • G) = 1
    rw [smul_neg]
    rw [← NormedSpace.exp_add_of_commute (Commute.refl (t • G)).neg_left]
    simp
  calc
    μ t = μ t * 1 := (mul_one _).symm
    _ = μ t * (e t * NormedSpace.exp ℝ (t • G)) := by rw [hcancel]
    _ = (μ t * e t) * NormedSpace.exp ℝ (t • G) := (mul_assoc _ _ _).symm
    _ = NormedSpace.exp ℝ (t • G) := by rw [hvalue, one_mul]

theorem continuousOn_semigroup_exp
    (μ : ℝ → A) (hcont : ContinuousOn μ (Set.Ici 0))
    (hzero : μ 0 = 1)
    (hsemigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      μ (s + t) = μ s * μ t) :
    ∃ G : A, ∀ t : ℝ, 0 ≤ t →
      μ t = NormedSpace.exp ℝ (t • G) := by
  let μext : ℝ → A := fun t => μ (max t 0)
  have hmax : Continuous (fun t : ℝ => max t 0) :=
    continuous_id.max continuous_const
  have hcont_ext : Continuous μext :=
    hcont.comp_continuous hmax (fun t => le_max_right t 0)
  have hzero_ext : μext 0 = 1 := by simpa [μext] using hzero
  have hsem_ext : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      μext (s + t) = μext s * μext t := by
    intro s t hs ht
    change μ (max (s + t) 0) = μ (max s 0) * μ (max t 0)
    rw [max_eq_left (add_nonneg hs ht), max_eq_left hs, max_eq_left ht]
    exact hsemigroup s t hs ht
  obtain ⟨G, hG⟩ := continuous_semigroup_has_right_generator
    μext hcont_ext hzero_ext hsem_ext
  refine ⟨G, ?_⟩
  intro t ht
  have h := semigroup_exp_of_generator μext hcont_ext hzero_ext
    hsem_ext G hG t ht
  simpa only [μext, max_eq_left ht] using h

theorem continuousOn_semigroup_exp_of_generator
    (μ : ℝ → A) (hcont : ContinuousOn μ (Set.Ici 0))
    (hzero : μ 0 = 1)
    (hsemigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      μ (s + t) = μ s * μ t)
    (G : A)
    (hG : Tendsto (fun h : ℝ => h⁻¹ • (μ h - μ 0))
      (𝓝[>] (0 : ℝ)) (𝓝 G))
    (t : ℝ) (ht : 0 ≤ t) :
    μ t = NormedSpace.exp ℝ (t • G) := by
  let μext : ℝ → A := fun u => μ (max u 0)
  have hmax : Continuous (fun u : ℝ => max u 0) :=
    continuous_id.max continuous_const
  have hcont_ext : Continuous μext :=
    hcont.comp_continuous hmax (fun u => le_max_right u 0)
  have hzero_ext : μext 0 = 1 := by simpa [μext] using hzero
  have hsem_ext : ∀ s u : ℝ, 0 ≤ s → 0 ≤ u →
      μext (s + u) = μext s * μext u := by
    intro s u hs hu
    change μ (max (s + u) 0) = μ (max s 0) * μ (max u 0)
    rw [max_eq_left (add_nonneg hs hu), max_eq_left hs, max_eq_left hu]
    exact hsemigroup s u hs hu
  have hGext : Tendsto (fun u : ℝ => u⁻¹ • (μext u - μext 0))
      (𝓝[>] (0 : ℝ)) (𝓝 G) := by
    apply hG.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : 0 ≤ u := le_of_lt (show 0 < u from hu)
    simp only [μext, max_eq_left hu', max_self]
  have hexp := semigroup_exp_of_generator μext hcont_ext hzero_ext
    hsem_ext G hGext t ht
  simpa only [μext, max_eq_left ht] using hexp

end AverageGenerator

end IndirectMultipliers
