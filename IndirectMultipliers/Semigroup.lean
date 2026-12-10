import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# One-parameter feedback laws

This file proves the exponential semigroup construction and uniqueness of
solutions to its linear ODE in a commutative Banach algebra, plus the concrete
binary OR law. It does not derive differentiability of an arbitrary continuous
finite-monoid convolution semigroup.
-/

namespace IndirectMultipliers

open scoped NNReal

theorem continuous_real_additive_linear (F : ℝ → ℝ) (hcont : Continuous F)
    (hadd : ∀ t u, F (t + u) = F t + F u) (t : ℝ) :
    F t = t * F 1 := by
  have hzero : F 0 = 0 := by
    have h := hadd 0 0
    simp only [zero_add] at h
    linarith
  let H : ℝ →+ ℝ :=
    { toFun := F
      map_zero' := hzero
      map_add' := hadd }
  have hsmul := map_real_smul H hcont t (1 : ℝ)
  simpa [H, smul_eq_mul] using hsmul

private theorem max_sub_max_neg (x : ℝ) :
    max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left hx, max_eq_right (by linarith)]
    ring

private noncomputable def nnAdditiveExtension (F : ℝ≥0 → ℝ) (x : ℝ) : ℝ :=
  F (Real.toNNReal x) - F (Real.toNNReal (-x))

private theorem nnAdditiveExtension_add (F : ℝ≥0 → ℝ)
    (hadd : ∀ t u, F (t + u) = F t + F u) (x y : ℝ) :
    nnAdditiveExtension F (x + y) =
      nnAdditiveExtension F x + nnAdditiveExtension F y := by
  have hparts : Real.toNNReal (x + y) + Real.toNNReal (-x) +
      Real.toNNReal (-y) =
      Real.toNNReal x + Real.toNNReal y + Real.toNNReal (-(x + y)) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, Real.coe_toNNReal']
    have hx := max_sub_max_neg x
    have hy := max_sub_max_neg y
    have hxy := max_sub_max_neg (x + y)
    linarith
  have hF := congrArg F hparts
  simp only [hadd] at hF
  unfold nnAdditiveExtension
  linarith

theorem continuous_nnreal_additive_linear (F : ℝ≥0 → ℝ) (hcont : Continuous F)
    (hadd : ∀ t u, F (t + u) = F t + F u) (t : ℝ≥0) :
    F t = (t : ℝ) * F 1 := by
  have hzero : F 0 = 0 := by
    have h := hadd 0 0
    simp only [zero_add] at h
    linarith
  have hGcont : Continuous (nnAdditiveExtension F) := by
    unfold nnAdditiveExtension
    exact (hcont.comp continuous_real_toNNReal).sub
      (hcont.comp (continuous_real_toNNReal.comp continuous_neg))
  have hlin := continuous_real_additive_linear (nnAdditiveExtension F)
    hGcont (nnAdditiveExtension_add F hadd) (t : ℝ)
  have hneg : Real.toNNReal (-(t : ℝ)) = 0 :=
    Real.toNNReal_of_nonpos (neg_nonpos.mpr t.property)
  have hneg1 : Real.toNNReal (-(1 : ℝ)) = 0 :=
    Real.toNNReal_of_nonpos (by norm_num)
  simpa [nnAdditiveExtension, Real.toNNReal_coe, hneg, hneg1, hzero] using hlin

noncomputable def expMark (t : ℝ) : ℝ := 1 - Real.exp (-t)

theorem expMark_lt_one (t : ℝ) : expMark t < 1 := by
  unfold expMark
  linarith [Real.exp_pos (-t)]

theorem expMark_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ expMark t := by
  unfold expMark
  have he : Real.exp (-t) ≤ 1 := (Real.exp_le_one_iff).mpr (by linarith)
  linarith

theorem expMark_add (t u : ℝ) :
    expMark (t + u) =
      expMark t + expMark u - expMark t * expMark u := by
  unfold expMark
  have h : -(t + u) = -t + -u := by ring
  rw [h, Real.exp_add]
  ring

theorem expMark_neg_log (p : ℝ) (hp : p < 1) :
    expMark (-Real.log (1 - p)) = p := by
  have hpos : 0 < 1 - p := by linarith
  simp [expMark, Real.exp_log hpos]

theorem or_log_uniqueness_unit_interval (f : ℝ → ℝ)
    (hcont : ContinuousOn f (Set.Ico (0 : ℝ) 1))
    (hhom : ∀ p q : ℝ, 0 ≤ p → p < 1 → 0 ≤ q → q < 1 →
      f (p + q - p * q) = f p + f q)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    f p = (-Real.log (1 - p)) * f (expMark 1) := by
  have hmarkcont : Continuous (fun t : ℝ≥0 => expMark (t : ℝ)) := by
    unfold expMark
    exact continuous_const.sub
      (Real.continuous_exp.comp (continuous_neg.comp continuous_subtype_val))
  have hmarkrange : ∀ t : ℝ≥0, expMark (t : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
    intro t
    exact ⟨expMark_nonneg _ t.property, expMark_lt_one _⟩
  have hFcont : Continuous (fun t : ℝ≥0 => f (expMark (t : ℝ))) := by
    simpa [Function.comp_def] using
      hcont.comp_continuous hmarkcont hmarkrange
  have hFadd : ∀ t u : ℝ≥0,
      f (expMark ((t + u : ℝ≥0) : ℝ)) =
        f (expMark (t : ℝ)) + f (expMark (u : ℝ)) := by
    intro t u
    rw [NNReal.coe_add, expMark_add]
    exact hhom _ _ (expMark_nonneg _ t.property) (expMark_lt_one _)
      (expMark_nonneg _ u.property) (expMark_lt_one _)
  have hp_nonneg : 0 ≤ 1 - p := by linarith
  have hp_le_one : 1 - p ≤ 1 := by linarith
  have hlog : 0 ≤ -Real.log (1 - p) := by
    have h := (Real.log_nonpos_iff hp_nonneg).mpr hp_le_one
    linarith
  have hlin := continuous_nnreal_additive_linear
    (fun t : ℝ≥0 => f (expMark (t : ℝ))) hFcont hFadd
    (Real.toNNReal (-Real.log (1 - p)))
  simpa [Real.coe_toNNReal _ hlog, expMark_neg_log p hp1] using hlin

theorem or_log_uniqueness (f : ℝ → ℝ)
    (hcont : ContinuousOn f (Set.Ico (0 : ℝ) 1))
    (hhom : ∀ p q : ℝ, 0 ≤ p → p < 1 → 0 ≤ q → q < 1 →
      f (p + q - p * q) = f p + f q)
    (hnonneg : ∀ p : ℝ, 0 ≤ p → p < 1 → 0 ≤ f p)
    (hnonzero : ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧ f p ≠ 0) :
    ∃ β : ℝ, 0 < β ∧ ∀ p : ℝ, 0 ≤ p → p < 1 →
      f p = -β⁻¹ * Real.log (1 - p) := by
  let c : ℝ := f (expMark 1)
  have hc0 : 0 ≤ c := hnonneg _ (expMark_nonneg 1 (by norm_num)) (expMark_lt_one 1)
  have hcne : c ≠ 0 := by
    intro hc
    obtain ⟨p, hp0, hp1, hpne⟩ := hnonzero
    have h := or_log_uniqueness_unit_interval f hcont hhom p hp0 hp1
    rw [show f (expMark 1) = 0 from hc] at h
    exact hpne (by simpa using h)
  have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hcne)
  refine ⟨c⁻¹, inv_pos.mpr hcpos, ?_⟩
  intro p hp0 hp1
  calc
    f p = (-Real.log (1 - p)) * c := by
      simpa [c] using or_log_uniqueness_unit_interval f hcont hhom p hp0 hp1
    _ = -((c⁻¹)⁻¹) * Real.log (1 - p) := by
      simp only [inv_inv]
      ring

/- This uses a stronger domain than the manuscript: f is continuous on all of
   ℝ, and the OR law holds also for negative p,q below 1. It formalizes the
   Cauchy step of the characterization, not the exact [0,1) theorem. -/
theorem or_log_uniqueness_extended (f : ℝ → ℝ) (hf : Continuous f)
    (hhom : ∀ p q : ℝ, p < 1 → q < 1 →
      f (p + q - p * q) = f p + f q)
    (p : ℝ) (hp : p < 1) :
    f p = (-Real.log (1 - p)) * f (expMark 1) := by
  have hmarkcont : Continuous expMark := by
    unfold expMark
    exact continuous_const.sub (Real.continuous_exp.comp continuous_neg)
  have hFcont : Continuous (fun t => f (expMark t)) := hf.comp hmarkcont
  have hFadd : ∀ t u, f (expMark (t + u)) =
      f (expMark t) + f (expMark u) := by
    intro t u
    rw [expMark_add]
    exact hhom _ _ (expMark_lt_one t) (expMark_lt_one u)
  have hlin := continuous_real_additive_linear
    (fun t => f (expMark t)) hFcont hFadd (-Real.log (1 - p))
  simpa only [expMark_neg_log p hp] using hlin

section ExponentialConverse

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

noncomputable def expFamily (G : A) (w : ℝ) : A :=
  NormedSpace.exp ℝ (w • G)

omit [CompleteSpace A] in
theorem expFamily_zero (G : A) : expFamily G 0 = 1 := by
  simp [expFamily, NormedSpace.exp_zero]

theorem expFamily_add (G : A) (u v : ℝ) :
    expFamily G (u + v) = expFamily G u * expFamily G v := by
  simp only [expFamily, add_smul, NormedSpace.exp_add]

noncomputable def compoundPoissonExp (κ : ℝ) (ν : A) (w : ℝ) : A :=
  expFamily (κ • (ν - 1)) w

omit [CompleteSpace A] in
theorem compoundPoissonExp_zero (κ : ℝ) (ν : A) :
    compoundPoissonExp κ ν 0 = 1 := expFamily_zero _

theorem compoundPoissonExp_add (κ : ℝ) (ν : A) (u v : ℝ) :
    compoundPoissonExp κ ν (u + v) =
      compoundPoissonExp κ ν u * compoundPoissonExp κ ν v :=
  expFamily_add _ _ _

omit [CompleteSpace A] in
theorem compoundPoissonExp_series (κ : ℝ) (ν : A) (w : ℝ) :
    compoundPoissonExp κ ν w =
      ∑' n : ℕ, (((n.factorial : ℝ)⁻¹) • (w • (κ • (ν - 1))) ^ n) := by
  simpa only [compoundPoissonExp, expFamily] using
    congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := A)) (w • (κ • (ν - 1)))

theorem convolution_ode_unique (μ : ℝ → A) (G : A)
    (hzero : μ 0 = 1)
    (hderiv : ∀ t : ℝ, HasDerivAt μ (μ t * G) t) (t : ℝ) :
    μ t = NormedSpace.exp ℝ (t • G) := by
  let e : ℝ → A := fun u => NormedSpace.exp ℝ (u • (-G))
  have hederiv (u : ℝ) : HasDerivAt e (e u * (-G)) u := by
    exact hasDerivAt_exp_smul_const (-G) u
  have hprod (u : ℝ) : HasDerivAt (fun v => μ v * e v) 0 u := by
    convert (hderiv u).mul (hederiv u) using 1;
      simp [e]; ring
  have hconst : μ t * e t = μ 0 * e 0 :=
    is_const_of_deriv_eq_zero
      (fun u => (hprod u).differentiableAt)
      (fun u => (hprod u).deriv) t 0
  have hvalue : μ t * e t = 1 := by
    simpa [e, hzero, NormedSpace.exp_zero] using hconst
  have hcancel : e t * NormedSpace.exp ℝ (t • G) = 1 := by
    change NormedSpace.exp ℝ (t • (-G)) *
      NormedSpace.exp ℝ (t • G) = 1
    rw [← NormedSpace.exp_add]
    simp [← smul_add, NormedSpace.exp_zero]
  calc
    μ t = μ t * 1 := by ring
    _ = μ t * (e t * NormedSpace.exp ℝ (t • G)) := by rw [hcancel]
    _ = (μ t * e t) * NormedSpace.exp ℝ (t • G) := by ring
    _ = NormedSpace.exp ℝ (t • G) := by rw [hvalue, one_mul]

end ExponentialConverse

section BinaryLaw

noncomputable def binaryZeroMass (β w : ℝ) : ℝ := Real.exp (-(β * w))

noncomputable def binaryOneMass (β w : ℝ) : ℝ := 1 - binaryZeroMass β w

theorem binary_mass_sum (β w : ℝ) :
    binaryZeroMass β w + binaryOneMass β w = 1 := by
  unfold binaryOneMass
  ring

theorem binary_zero_pos (β w : ℝ) : 0 < binaryZeroMass β w := by
  exact Real.exp_pos _

theorem binary_zero_le_one (β w : ℝ) (hβ : 0 ≤ β) (hw : 0 ≤ w) :
    binaryZeroMass β w ≤ 1 := by
  unfold binaryZeroMass
  rw [Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hβ hw)

theorem binary_one_nonneg (β w : ℝ) (hβ : 0 ≤ β) (hw : 0 ≤ w) :
    0 ≤ binaryOneMass β w := by
  unfold binaryOneMass
  linarith [binary_zero_le_one β w hβ hw]

theorem binaryZeroMass_add (β u v : ℝ) :
    binaryZeroMass β (u + v) =
      binaryZeroMass β u * binaryZeroMass β v := by
  unfold binaryZeroMass
  have h : -(β * (u + v)) = -(β * u) + -(β * v) := by ring
  rw [h, Real.exp_add]

theorem binaryOneMass_or (β u v : ℝ) :
    binaryOneMass β (u + v) =
      binaryOneMass β u + binaryOneMass β v -
        binaryOneMass β u * binaryOneMass β v := by
  unfold binaryOneMass
  rw [binaryZeroMass_add]
  ring

end BinaryLaw

end IndirectMultipliers
