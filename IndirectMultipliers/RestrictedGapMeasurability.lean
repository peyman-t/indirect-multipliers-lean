import IndirectMultipliers.SaddleJensen
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Continuity, hence measurability, of the compact restricted saddle gap. -/

namespace IndirectMultipliers.RestrictedGapMeasurability

open MeasureTheory
open IndirectMultipliers.SaddleJensen

variable {E H Ω : Type*}
variable [TopologicalSpace E] [TopologicalSpace H]

theorem restrictedGap_continuous
    (X : Set E) (Λ : Set H) (L : E → H → ℝ)
    (hX : IsCompact X) (hΛ : IsCompact Λ)
    (hL : Continuous (fun p : E × H => L p.1 p.2)) :
    Continuous (fun p : E × H => restrictedGap X Λ L p.1 p.2) := by
  have hswap : Continuous (fun p : H × E => L p.2 p.1) :=
    hL.comp (continuous_snd.prodMk continuous_fst)
  have hsup : Continuous (fun v : H =>
      sSup ((fun u : E => L u v) '' X)) :=
    hX.continuous_sSup hswap
  have hinf : Continuous (fun u : E =>
      sInf ((fun v : H => L u v) '' Λ)) :=
    hΛ.continuous_sInf hL
  have hsup_set (v : H) :
      {r : ℝ | ∃ u ∈ X, r = L u v} =
      (fun u : E => L u v) '' X := by
    ext r
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
  have hinf_set (u : E) :
      {r : ℝ | ∃ v ∈ Λ, r = L u v} =
      (fun v : H => L u v) '' Λ := by
    ext r
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
  convert (hsup.comp continuous_snd).sub (hinf.comp continuous_fst) using 1
  funext p
  simp only [restrictedGap, hsup_set, hinf_set, Function.comp_apply]

theorem restrictedGap_measurable
    [MeasurableSpace Ω] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace H] [OpensMeasurableSpace H]
    (X : Set E) (Λ : Set H) (L : E → H → ℝ)
    (hX : IsCompact X) (hΛ : IsCompact Λ)
    (hL : Continuous (fun p : E × H => L p.1 p.2))
    (xbar : Ω → E) (lambar : Ω → H)
    (hx : Measurable xbar) (hlam : Measurable lambar) :
    Measurable (fun ω => restrictedGap X Λ L (xbar ω) (lambar ω)) :=
  (restrictedGap_continuous X Λ L hX hΛ hL).measurable.comp
    (hx.prodMk hlam)

/-- Measurability of the manuscript's restricted gap at finite arithmetic
averages follows from measurable iterates and compact feasible sets. -/
theorem restrictedGap_measurable_fin_average
    [MeasurableSpace Ω] {T p q : ℕ}
    (X : Set (Fin p → ℝ)) (Λ : Set (Fin q → ℝ))
    (L : (Fin p → ℝ) → (Fin q → ℝ) → ℝ)
    (hX : IsCompact X) (hΛ : IsCompact Λ)
    (hL : Continuous (fun a : (Fin p → ℝ) × (Fin q → ℝ) => L a.1 a.2))
    (x : Fin T → Ω → Fin p → ℝ)
    (lam : Fin T → Ω → Fin q → ℝ)
    (hx : ∀ t, Measurable (x t))
    (hlam : ∀ t, Measurable (lam t)) :
    Measurable (fun ω => restrictedGap X Λ L
      (average (fun t => x t ω))
      (average (fun t => lam t ω))) := by
  have hxavg : Measurable (fun ω => average (fun t => x t ω)) := by
    change Measurable (fun ω => ∑ t : Fin T, (1 / (T : ℝ)) • x t ω)
    exact Finset.measurable_sum Finset.univ
      (fun t _ => by simpa only [Pi.smul_apply] using
        (hx t).const_smul (1 / (T : ℝ)))
  have hlamavg : Measurable (fun ω => average (fun t => lam t ω)) := by
    change Measurable (fun ω => ∑ t : Fin T, (1 / (T : ℝ)) • lam t ω)
    exact Finset.measurable_sum Finset.univ
      (fun t _ => by simpa only [Pi.smul_apply] using
        (hlam t).const_smul (1 / (T : ℝ)))
  exact restrictedGap_measurable X Λ L hX hΛ hL _ _ hxavg hlamavg

end IndirectMultipliers.RestrictedGapMeasurability
