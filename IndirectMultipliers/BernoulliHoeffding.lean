import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Real
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! Hoeffding's sharp moment-generating-function bound for binary random variables. -/

namespace IndirectMultipliers.BernoulliHoeffding

private noncomputable def a (p t : ℝ) : ℝ := 1 - p + p * exp t
private noncomputable def g (p t : ℝ) : ℝ := t ^ 2 / 8 - log (a p t) + p * t
private noncomputable def gp (p t : ℝ) : ℝ := t / 4 - p * exp t / a p t + p

private lemma a_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    0 < a p t := by
  unfold a
  by_cases hp : p = 0
  · simp [hp]
  · have hp' : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
    have := mul_pos hp' (exp_pos t)
    linarith

private lemma a_hasDerivAt (p t : ℝ) :
    HasDerivAt (a p) (p * exp t) t := by
  convert ((hasDerivAt_const t (1 - p)).add
    ((hasDerivAt_exp t).const_mul p)) using 1
  ring

private lemma g_hasDerivAt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    HasDerivAt (g p) (t / 4 - p * exp t / a p t + p) t := by
  have ha := a_hasDerivAt p t
  have halog := (hasDerivAt_log (ne_of_gt (a_pos hp0 hp1 t))).comp t ha
  have hpow := (hasDerivAt_id t).pow 2
  have hlin := (hasDerivAt_id t).const_mul p
  convert ((hpow.div_const 8).sub halog).add hlin using 1
  all_goals simp [g, a, Function.comp_def, id_eq]; ring

private lemma gp_hasDerivAt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    HasDerivAt (gp p) (1 / 4 - p * (1 - p) * exp t / (a p t) ^ 2) t := by
  have hnum := (hasDerivAt_exp t).const_mul p
  have hden := a_hasDerivAt p t
  have hfrac := hnum.div hden (ne_of_gt (a_pos hp0 hp1 t))
  have h := ((hasDerivAt_id t).div_const 4).sub hfrac |>.add (hasDerivAt_const t p)
  convert h using 1
  unfold a
  ring

private lemma gp_deriv_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    0 ≤ deriv (gp p) t := by
  rw [(gp_hasDerivAt hp0 hp1 t).deriv]
  have ha : 0 < a p t := a_pos hp0 hp1 t
  have hsq := sq_nonneg ((1 - p) - p * exp t)
  have hbound : p * (1 - p) * exp t / (a p t) ^ 2 ≤ (1 : ℝ) / 4 := by
    apply (div_le_iff₀ (sq_pos_of_pos ha)).2
    dsimp [a] at *
    nlinarith [hsq]
  linarith

private lemma g_convex {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ConvexOn ℝ Set.univ (g p) := by
  have hgdiff : Differentiable ℝ (g p) :=
    fun t => (g_hasDerivAt hp0 hp1 t).differentiableAt
  have hgpdiff : Differentiable ℝ (gp p) :=
    fun t => (gp_hasDerivAt hp0 hp1 t).differentiableAt
  have hderiv : deriv (g p) = gp p := by
    funext t
    simpa [gp] using (g_hasDerivAt hp0 hp1 t).deriv
  apply Monotone.convexOn_univ_of_deriv hgdiff
  rw [hderiv]
  exact monotone_of_deriv_nonneg hgpdiff (gp_deriv_nonneg hp0 hp1)

private lemma g_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    0 ≤ g p t := by
  have hconv := g_convex hp0 hp1
  have hg0 : g p 0 = 0 := by norm_num [g, a]
  have hder0 : HasDerivAt (g p) 0 0 := by
    convert g_hasDerivAt hp0 hp1 0 using 1
    norm_num [a]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hslope := hconv.slope_le_of_hasDerivAt (by simp) (by simp) ht hder0
    rw [slope_def_field] at hslope
    have hden : 0 < 0 - t := by linarith
    have hmul := (div_le_iff₀ hden).mp hslope
    rw [hg0] at hmul
    linarith
  · simp [hg0]
  · have hslope := hconv.le_slope_of_hasDerivAt (by simp) (by simp) ht hder0
    rw [slope_def_field] at hslope
    simp only [sub_zero] at hslope
    have hmul := (le_div_iff₀ ht).mp hslope
    rw [hg0] at hmul
    linarith

private lemma scalar_hoeffding {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (t : ℝ) :
    exp (-p * t) * a p t ≤ exp (t ^ 2 / 8) := by
  have hlog : log (a p t) ≤ t ^ 2 / 8 + p * t := by
    have hg := g_nonneg hp0 hp1 t
    dsimp [g] at hg
    linarith
  have hexp := exp_le_exp.mpr hlog
  rw [exp_log (a_pos hp0 hp1 t)] at hexp
  have hmul := mul_le_mul_of_nonneg_left hexp (exp_nonneg (-p * t))
  rw [← exp_add] at hmul
  convert hmul using 1
  ring

/-- A binary random variable centered at its mean is sub-Gaussian with the
sharp universal parameter `1/4`. This is Hoeffding's lemma for `[0,1]`-valued
binary samples. -/
theorem binary_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : Integrable X μ)
    (hbinary : ∀ ω, X ω = 0 ∨ X ω = 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmean : μ[X] = p) :
    HasSubgaussianMGF (fun ω => X ω - p) (1 / 4) μ := by
  have hpoint (t : ℝ) (ω : Ω) :
      exp (t * (X ω - p)) = exp (-p * t) +
        (exp ((1 - p) * t) - exp (-p * t)) * X ω := by
    rcases hbinary ω with hz | ho
    · simp only [hz, mul_zero, add_zero]
      congr 1
      ring
    · simp only [ho, mul_one]
      rw [show t * (1 - p) = (1 - p) * t by ring]
      ring
  constructor
  · intro t
    let d := exp ((1 - p) * t) - exp (-p * t)
    have hlin : Integrable (fun ω => exp (-p * t) + d * X ω) μ :=
      (integrable_const (exp (-p * t))).add (hX.const_mul d)
    convert hlin using 1
    funext ω
    exact hpoint t ω
  · intro t
    let d := exp ((1 - p) * t) - exp (-p * t)
    have hmgf : mgf (fun ω => X ω - p) μ t = exp (-p * t) * a p t := by
      calc
        mgf (fun ω => X ω - p) μ t = exp (-p * t) + d * p := by
          simp only [mgf]
          simp_rw [hpoint t]
          rw [integral_add (integrable_const (exp (-p * t))) (hX.const_mul d)]
          rw [integral_const_mul]
          simp [hmean]
        _ = exp (-p * t) * a p t := by
          dsimp [d, a]
          rw [show (1 - p) * t = -p * t + t by ring, exp_add]
          ring
    rw [hmgf]
    convert scalar_hoeffding hp0 hp1 t using 1
    norm_num
    ring

end IndirectMultipliers.BernoulliHoeffding

