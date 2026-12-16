import IndirectMultipliers.HardBudget

/-! The full-horizon predictable transform in the pathwise prefix proof has
mean zero. Both auxiliary sequences are constructed here from the filtration.
No stopping-time premise is placed on the random prefix. -/

namespace IndirectMultipliers.HardBudget

open MeasureTheory
open IndirectMultipliers.ProjectedRegret
open IndirectMultipliers.StochasticGap
open IndirectMultipliers.OracleBudget

noncomputable section

variable {Ω : Type*} {d : ℕ}

def auxY (P : (Fin d → ℝ) → Fin d → ℝ) (u : Fin d → ℝ)
    (γ : ℝ) (ξ : ℕ → Ω → Fin d → ℝ) : ℕ → Ω → Fin d → ℝ
  | 0 => fun _ => u
  | t+1 => fun ω => P (fun i => auxY P u γ ξ t ω i + γ*ξ t ω i)

def auxA (D γ : ℝ) (z y ξ : ℕ → Ω → Fin d → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 1
  | t+1 => fun ω => clip (auxA D γ z y ξ t ω + γ*score (ξ t ω) (y t ω) (z t ω)/D^2)

private theorem auxA_mem (D γ : ℝ) (z y ξ : ℕ → Ω → Fin d → ℝ)
    (t : ℕ) (ω : Ω) : auxA D γ z y ξ t ω ∈ Set.Icc (0:ℝ) 1 := by
  cases t with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ t => exact clip_mem _

private theorem auxA_predictable
    (m : ℕ → MeasurableSpace Ω) (hmono : Monotone m) (D γ : ℝ)
    (z y ξ : ℕ → Ω → Fin d → ℝ)
    (hz : ∀ t, Measurable[m t] (z t)) (hy : ∀ t, Measurable[m t] (y t))
    (hξ : ∀ t, Measurable[m (t+1)] (ξ t)) :
    ∀ t, Measurable[m t] (auxA D γ z y ξ t) := by
  intro t
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    letI : MeasurableSpace Ω := m (t+1)
    have hz' := (hz t).mono (hmono (Nat.le_succ t)) le_rfl
    have hy' := (hy t).mono (hmono (Nat.le_succ t)) le_rfl
    have ha' := ih.mono (hmono (Nat.le_succ t)) le_rfl
    have hs : Measurable (fun ω => score (ξ t ω) (y t ω) (z t ω)) := by
      unfold score dot
      apply Finset.measurable_sum
      intro i _
      exact ((measurable_pi_iff.mp (hξ t)) i).mul
        (((measurable_pi_iff.mp hy') i).sub ((measurable_pi_iff.mp hz') i))
    have hclip : Continuous clip := by
      unfold clip
      exact continuous_const.max (continuous_id.min continuous_const)
    rw [auxA]
    exact hclip.measurable.comp (ha'.add ((measurable_const.mul hs).div_const _))

variable [m₀ : MeasurableSpace Ω]

def transform (a : ℕ → Ω → ℝ) (z y ξ : ℕ → Ω → Fin d → ℝ)
    (U : ℕ) (ω : Ω) : ℝ :=
  ∑ t : Fin U, a t ω * score (ξ t ω) (y t ω) (z t ω)

private theorem transform_zero
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : ℕ)
    (m : ℕ → MeasurableSpace Ω) (hm : ∀ t, m t ≤ m₀)
    (hsigma : ∀ t, SigmaFinite (μ.trim (hm t)))
    (D γ : ℝ) (hmono : Monotone m)
    (z y ξ : ℕ → Ω → Fin d → ℝ)
    (hz : ∀ t, Measurable[m t] (z t)) (hy : ∀ t, Measurable[m t] (y t))
    (hξ : ∀ t, Measurable[m (t+1)] (ξ t))
    (hd : ∀ t ω, Real.sqrt (sqDist (y t ω) (z t ω)) ≤ D)
    (hint : ∀ t : Fin U, Integrable (fun ω => sqNorm (ξ t ω)) μ)
    (hzero : ∀ (t : Fin U) i, μ[(fun ω => ξ t ω i)|m t] =ᵐ[μ] 0) :
    Integrable (transform (auxA D γ z y ξ) z y ξ U) μ ∧
      (∫ ω, transform (auxA D γ z y ξ) z y ξ U ω ∂μ) = 0 := by
  let a := auxA D γ z y ξ
  let v := fun (t : Fin U) (ω : Ω) (i : Fin d) => a t ω * (y t ω i - z t ω i)
  let x := fun (t : Fin U) => ξ t
  have hmeas : ∀ (t : Fin U) i, AEStronglyMeasurable (fun ω => x t ω i) μ := by
    intro t i
    exact ((measurable_pi_iff.mp ((hξ t).mono (hm _) le_rfl)) i).aestronglyMeasurable
  have hcoord := IndirectMultipliers.PairMoment.noise_coordinate_moments_of_sqnorm
    μ x hmeas hint
  have hxi (t : Fin U) (i : Fin d) : Integrable (fun ω => x t ω i) μ :=
    (hcoord.1 t i).integrable one_le_two
  have hp (t : Fin U) (i : Fin d) : StronglyMeasurable[m t]
      (fun ω => v t ω i - (0 : Fin d → ℝ) i) := by
    letI : MeasurableSpace Ω := m t
    have ha := auxA_predictable m hmono D γ z y ξ hz hy hξ t
    exact ((ha.mul (((measurable_pi_iff.mp (hy t)) i).sub
      ((measurable_pi_iff.mp (hz t)) i))).sub measurable_const).stronglyMeasurable
  have hprod (t : Fin U) (i : Fin d) : Integrable
      (fun ω => (v t ω i - (0 : Fin d → ℝ) i) * x t ω i) μ := by
    apply (hxi t i).bdd_mul' (c:=D) ((hp t i).mono (hm t)).aestronglyMeasurable
    filter_upwards [] with ω
    have hsingle : (y t ω i - z t ω i)^2 ≤ sqDist (y t ω) (z t ω) :=
      Finset.single_le_sum (fun j _ => sq_nonneg (y t ω j - z t ω j)) (Finset.mem_univ i)
    have he : |y t ω i - z t ω i| ≤ D := by
      simpa only [Real.sqrt_sq_eq_abs] using (Real.sqrt_le_sqrt hsingle).trans (hd t ω)
    have ham : a t ω ∈ Set.Icc (0:ℝ) 1 := auxA_mem D γ z y ξ t ω
    simp only [v, Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg ham.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ham.2).trans he
  have heq : transform a z y ξ U =
      (fun ω => ∑ t : Fin U, dot (x t ω) (fun i => v t ω i - (0 : Fin d → ℝ) i)) := by
    funext ω
    unfold transform
    apply Finset.sum_congr rfl
    intro t _
    unfold score dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [x, v, Pi.zero_apply, sub_zero]
    ring
  change Integrable (transform a z y ξ U) μ ∧ (∫ ω, transform a z y ξ U ω ∂μ) = 0
  rw [heq]
  exact IndirectMultipliers.PredictableDot.predictable_dot_sum_integrable_and_zero
    μ (fun t : Fin U => m t) (fun t => hm t) (fun t => hsigma t) v x 0 hp hxi hprod hzero

omit m₀ in
/-- Converting N to its lower bound L does not multiply the bias by U/L.
We use the noise estimate on the empty prefix to check the sign first. -/
theorem selected_path {L U : ℕ} (hL : 0 < L) (N : Ω → ℕ)
    (Z : Set (Fin d → ℝ)) (P : (Fin d → ℝ) → Fin d → ℝ)
    (η D bias γ : ℝ) (hη : 0 < η) (hγ : 0 < γ)
    (z y F Fhat b ξ : ℕ → Ω → Fin d → ℝ) (a : ℕ → Ω → ℝ)
    (hne : ∀ w c, sqDist (P w) (P c) ≤ sqDist w c)
    (hfix : ∀ u ∈ Z, P u = u) (ω : Ω)
    (hl : L ≤ N ω) (hu : N ω ≤ U)
    (hy : ∀ t, y (t+1) ω = P (fun i => y t ω i + γ*ξ t ω i))
    (hy₀ : ∀ u ∈ Z, sqDist (y 0 ω) u ≤ D^2)
    (hd : ∀ t, sqDist (y t ω) (z t ω) ≤ D^2)
    (ha₀ : a 0 ω = 1)
    (ha : ∀ t, a (t+1) ω = clip (a t ω+γ*score (ξ t ω) (y t ω) (z t ω)/D^2))
    (hz : ∀ t, z (t+1) ω = P (fun i => z t ω i - η*Fhat t ω i))
    (hzmem : z 0 ω ∈ Z)
    (hz₀ : ∀ u ∈ Z, sqDist (z 0 ω) u ≤ D^2)
    (horacle : ∀ t i, Fhat t ω i = F t ω i + b t ω i + ξ t ω i)
    (hb : ∀ t, Real.sqrt (sqNorm (b t ω)) ≤ bias)
    (hdiam : ∀ u ∈ Z, ∀ t, Real.sqrt (sqDist (z t ω) u) ≤ D)
    (gap : Ω → ℝ)
    (hgap : gap ω ≤ linearizedSup Z (fun t : Fin (N ω) => F t)
      (fun t => z t) ω / (N ω : ℝ)) :
    (gap ω - D*bias)*(L:ℝ) ≤
      regretBudget D η (fun t : Fin U => Fhat t) ω +
      2 * regretBudget D γ (fun t : Fin U => ξ t) ω +
      transform a z y ξ U ω := by
  let C := (D^2+η^2 * ∑ t ∈ Finset.range U, sqNorm (Fhat t ω))/(2*η)
  let B := (D^2+γ^2 * ∑ t ∈ Finset.range U, sqNorm (ξ t ω))/γ
  let R := ∑ t ∈ Finset.range U, a t ω * score (ξ t ω) (y t ω) (z t ω)
  have hnoise : 0 ≤ B+R := by
    have h := noise_prefix (Nat.zero_le U) P (z 0 ω) D γ hγ
      (fun t => z t ω) (fun t => y t ω) (fun t => ξ t ω) (fun t => a t ω)
      hne (hfix _ hzmem) hy (hy₀ _ hzmem) hd ha₀ ha
    simpa only [Finset.range_zero, Finset.sum_empty, neg_zero] using h
  have hc : 0 ≤ C := by
    have hs := Finset.sum_nonneg (s := Finset.range U) (fun t _ => sqNorm_nonneg (Fhat t ω))
    unfold C
    positivity
  have hsup : linearizedSup Z (fun t : Fin (N ω) => F t) (fun t => z t) ω ≤
      C + (N ω:ℝ)*D*bias + B + R := by
    apply csSup_le
    · exact ⟨_, z 0 ω, hzmem, rfl⟩
    · rintro _ ⟨u, huw, rfl⟩
      have h := oracle_prefix hu P u η D bias γ hη hγ
        (fun t => z t ω) (fun t => y t ω) (fun t => F t ω)
        (fun t => Fhat t ω) (fun t => b t ω) (fun t => ξ t ω)
        (fun t => a t ω) hne (hfix _ huw) hy (hy₀ _ huw) hd ha₀ ha hz
        (hz₀ _ huw) horacle hb (hdiam _ huw)
      change (∑ t : Fin (N ω), score (F t ω) (z t ω) u) ≤ _
      rw [← Fin.sum_univ_eq_sum_range (fun t => score (F t ω) (z t ω) u) (N ω)] at h
      exact h
  have hr : 0 < (N ω:ℝ) := by exact_mod_cast hL.trans_le hl
  have hin : (gap ω-D*bias)*(N ω:ℝ) ≤ C+B+R := by
    linarith only [hsup, (le_div_iff₀ hr).mp hgap]
  have hbudget : (gap ω-D*bias)*(L:ℝ) ≤ C+B+R := by
    by_cases hpos : 0 ≤ gap ω-D*bias
    · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hl : (L:ℝ) ≤ N ω) hpos).trans hin
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos) (by positivity)).trans
        (by linarith only [hnoise,hc])
  have heq : 2 * regretBudget D γ (fun t : Fin U => ξ t) ω = B := by
    unfold regretBudget B
    rw [← Fin.sum_univ_eq_sum_range]
    ring
  rw [heq]
  unfold C R at hbudget
  simp_rw [← Fin.sum_univ_eq_sum_range] at hbudget
  exact hbudget

/-- Expected gap for any reported prefix in [L,U]. The only input involving
the gap is the same deterministic saddle-to-linearized comparison used in
Theorem 14 (proved for all positive horizons in pair_gap_pathwise).
Conditional second moments are required only through the longest prefix. -/
theorem hard_budget_expected_gap
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L U : ℕ} (hL : 0 < L)
    (N : Ω → ℕ) (hl : ∀ ω, L ≤ N ω) (hu : ∀ ω, N ω ≤ U)
    (Z : Set (Fin d → ℝ)) (P : (Fin d → ℝ) → Fin d → ℝ)
    (u₀ : Fin d → ℝ) (hu₀ : u₀ ∈ Z)
    (η D G V bias γ : ℝ) (hη : 0 < η) (hγ : 0 < γ) (hV : 0 ≤ V)
    (z F Fhat b ξ : ℕ → Ω → Fin d → ℝ)
    (hne : ∀ w c, sqDist (P w) (P c) ≤ sqDist w c)
    (hfix : ∀ u ∈ Z, P u = u) (hproj : ∀ w, P w ∈ Z)
    (hz : ∀ ω t, z (t+1) ω = P (fun i => z t ω i - η*Fhat t ω i))
    (hzmem : ∀ t ω, z t ω ∈ Z)
    (horacle : ∀ ω t i, Fhat t ω i = F t ω i + b t ω i + ξ t ω i)
    (hb : ∀ ω t, Real.sqrt (sqNorm (b t ω)) ≤ bias)
    (hdiam : ∀ u ∈ Z, ∀ w ∈ Z, Real.sqrt (sqDist u w) ≤ D)
    (m : ℕ → MeasurableSpace Ω) (hm : ∀ t, m t ≤ m₀) (hmono : Monotone m)
    (hsigma : ∀ t, SigmaFinite (μ.trim (hm t)))
    (hzmeas : ∀ t, Measurable[m t] (z t))
    (hξ : ∀ t, Measurable[m (t+1)] (ξ t))
    (hint : ∀ t : Fin U, Integrable (fun ω => sqNorm (ξ t ω)) μ)
    (hzero : ∀ (t : Fin U) i, μ[(fun ω => ξ t ω i)|m t] =ᵐ[μ] 0)
    (hvar : ∀ t : Fin U, ∀ᵐ ω ∂μ, μ[(fun w => sqNorm (ξ t w))|m t] ω ≤ V)
    (hFint : ∀ t : Fin U, Integrable (fun ω => sqNorm (Fhat t ω)) μ)
    (hG : ∀ t : Fin U, ∀ᵐ ω ∂μ, μ[(fun w => sqNorm (Fhat t w))|m t] ω ≤ G^2)
    (gap : Ω → ℝ) (hgapint : Integrable gap μ)
    (hgap : ∀ ω, gap ω ≤ linearizedSup Z (fun t : Fin (N ω) => F t)
      (fun t => z t) ω / (N ω : ℝ)) :
    (∫ ω, gap ω ∂μ) ≤ D*bias +
      (D^2/(2*η) + η*(U:ℝ)*G^2/2 + D^2/γ + γ*(U:ℝ)*V) / (L:ℝ) := by
  let y := auxY P u₀ γ ξ
  let a := auxA D γ z y ξ
  let C := regretBudget D η (fun t : Fin U => Fhat t)
  let B := regretBudget D γ (fun t : Fin U => ξ t)
  let R := transform a z y ξ U
  have hy (ω : Ω) (t : ℕ) : y (t+1) ω = P (fun i => y t ω i + γ*ξ t ω i) := rfl
  have hymem (t : ℕ) (ω : Ω) : y t ω ∈ Z := by
    cases t with
    | zero => exact hu₀
    | succ t => exact hproj _
  have hymeas : ∀ t, Measurable[m t] (y t) :=
    (IndirectMultipliers.ProjectionFiltration.adapted_projected_recursion m hmono P hne
      (-γ) u₀ y ξ (fun _ => rfl) hξ (fun ω t => by simp [hy])).1
  have hd (t : ℕ) (ω : Ω) : Real.sqrt (sqDist (y t ω) (z t ω)) ≤ D :=
    hdiam _ (hymem t ω) _ (hzmem t ω)
  have hdiam2 (u : Fin d → ℝ) (hu' : u ∈ Z) (w : Fin d → ℝ) (hw : w ∈ Z) :
      sqDist u w ≤ D^2 := by
    have hh := hdiam u hu' w hw
    exact (Real.sqrt_le_iff.mp hh).2
  have hr : Integrable R μ ∧ (∫ ω, R ω ∂μ) = 0 :=
    transform_zero μ U m hm hsigma D γ hmono z y ξ hzmeas hymeas hξ hd hint hzero
  have hf (t : Fin U) : (∫ ω, sqNorm (Fhat t ω) ∂μ) ≤ G^2 := by
    letI : SigmaFinite (μ.trim (hm t)) := hsigma t
    exact IndirectMultipliers.ConditionalMoment.integral_le_of_conditional_expectation_le
      μ (m t) (hm t) _ (hFint t) _ (hG t)
  have hn (t : Fin U) : (∫ ω, sqNorm (ξ t ω) ∂μ) ≤ (Real.sqrt V)^2 := by
    rw [Real.sq_sqrt hV]
    letI : SigmaFinite (μ.trim (hm t)) := hsigma t
    exact IndirectMultipliers.ConditionalMoment.integral_le_of_conditional_expectation_le
      μ (m t) (hm t) _ (hint t) _ (hvar t)
  have hc : Integrable C μ ∧ (∫ ω, C ω ∂μ) ≤ D^2/(2*η)+η*(U:ℝ)*G^2/2 :=
    regret_budget_integrable_and_mean μ D η G hη (fun t : Fin U => Fhat t) hFint hf
  have hb' : Integrable B μ ∧ (∫ ω, B ω ∂μ) ≤ D^2/(2*γ)+γ*(U:ℝ)*V/2 := by
    have h := regret_budget_integrable_and_mean μ D γ (Real.sqrt V) hγ
      (fun t : Fin U => ξ t) hint hn
    rw [Real.sq_sqrt hV] at h
    exact h
  have hpoint (ω : Ω) : (gap ω-D*bias)*(L:ℝ) ≤ C ω+2*B ω+R ω :=
    selected_path hL N Z P η D bias γ hη hγ z y F Fhat b ξ a hne hfix ω
      (hl ω) (hu ω) (hy ω) (hdiam2 _ hu₀)
      (fun t => hdiam2 _ (hymem t ω) _ (hzmem t ω)) rfl (fun _ => rfl)
      (hz ω) (hzmem _ ω) (hdiam2 _ (hzmem _ ω)) (horacle ω) (hb ω)
      (fun u hu' t => hdiam _ (hzmem t ω) u hu') gap (hgap ω)
  have hmono' := integral_mono_ae
    (show Integrable (fun ω => (gap ω-D*bias)*(L:ℝ)) μ from
      (hgapint.sub (integrable_const _)).mul_const _)
    (show Integrable (fun ω => C ω+2*B ω+R ω) μ from
      (hc.1.add (hb'.1.const_mul _)).add hr.1)
    (Filter.Eventually.of_forall hpoint)
  rw [integral_mul_const, integral_sub hgapint (integrable_const _), integral_const,
      integral_add (show Integrable (fun ω => C ω+2*B ω) μ from
        hc.1.add (hb'.1.const_mul 2)) hr.1,
      integral_add hc.1 (hb'.1.const_mul _), integral_const_mul, hr.2] at hmono'
  simp only [measureReal_univ_eq_one, one_smul] at hmono'
  rw [← sub_le_iff_le_add', le_div_iff₀ (by exact_mod_cast hL : 0 < (L:ℝ))]
  have he : 2 * (D^2/(2*γ)) = D^2/γ := by ring
  linarith only [hb'.2,hc.2,hmono',he]

theorem optimal_noise_coefficient (D V : ℝ) {U : ℕ} (hD : 0 < D) (hV : 0 < V)
    (hU : 0 < U) :
    D^2/(D/Real.sqrt ((U:ℝ)*V)) + (D/Real.sqrt ((U:ℝ)*V))*(U:ℝ)*V =
      2*D*Real.sqrt ((U:ℝ)*V) := by
  have h : 0 < (U:ℝ)*V := by positivity
  have hs := Real.sqrt_pos.2 h
  have hsq := Real.sq_sqrt h.le
  generalize Real.sqrt ((U:ℝ)*V) = s at *
  rw [mul_assoc (D/s), ← hsq]
  field_simp
  ring

end

end IndirectMultipliers.HardBudget
