import IndirectMultipliers.RestrictedGapMeasurability
import Mathlib.Topology.Compactness.Compact

/-! Value-function continuity for a Lagrangian continuous only on the compact
primal-dual domain. -/

namespace IndirectMultipliers.RestrictedGapContinuousOn

open IndirectMultipliers.SaddleJensen

theorem restrictedGap_on_subtypes_continuous
    {E H : Type*} [TopologicalSpace E] [TopologicalSpace H]
    (X : Set E) (Λ : Set H) (L : E → H → ℝ)
    (hX : IsCompact X) (hΛ : IsCompact Λ)
    (hL : ContinuousOn (fun p : E × H => L p.1 p.2) (X ×ˢ Λ)) :
    Continuous (fun p : X × Λ => restrictedGap X Λ L p.1.1 p.2.1) := by
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hX
  letI : CompactSpace Λ := isCompact_iff_compactSpace.mp hΛ
  have hmap : Continuous (fun p : X × Λ => ((p.1 : E), (p.2 : H))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hmem (p : X × Λ) : ((p.1 : E), (p.2 : H)) ∈ X ×ˢ Λ :=
    ⟨p.1.2, p.2.2⟩
  have hLsub : Continuous (fun p : X × Λ => L p.1.1 p.2.1) := by
    simpa [Function.comp_def] using hL.comp_continuous hmap hmem
  have hswap : Continuous (fun p : Λ × X => L p.2.1 p.1.1) :=
    hLsub.comp (continuous_snd.prodMk continuous_fst)
  have hsup : Continuous (fun v : Λ =>
      sSup ((fun u : X => L u.1 v.1) '' Set.univ)) :=
    (isCompact_univ : IsCompact (Set.univ : Set X)).continuous_sSup hswap
  have hinf : Continuous (fun u : X =>
      sInf ((fun v : Λ => L u.1 v.1) '' Set.univ)) :=
    (isCompact_univ : IsCompact (Set.univ : Set Λ)).continuous_sInf hLsub
  have hsup_set (v : Λ) :
      {r : ℝ | ∃ u ∈ X, r = L u v.1} =
      (fun u : X => L u.1 v.1) '' Set.univ := by
    ext r
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, Set.mem_univ _, rfl⟩
    · rintro ⟨⟨u, hu⟩, _, rfl⟩
      exact ⟨u, hu, rfl⟩
  have hinf_set (u : X) :
      {r : ℝ | ∃ v ∈ Λ, r = L u.1 v} =
      (fun v : Λ => L u.1 v.1) '' Set.univ := by
    ext r
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, Set.mem_univ _, rfl⟩
    · rintro ⟨⟨v, hv⟩, _, rfl⟩
      exact ⟨v, hv, rfl⟩
  convert (hsup.comp continuous_snd).sub (hinf.comp continuous_fst) using 1
  funext p
  simp only [restrictedGap, hsup_set, hinf_set, Function.comp_apply]

theorem restrictedGap_measurable_of_continuousOn
    {E H Ω : Type*} [TopologicalSpace E] [TopologicalSpace H]
    [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace H] [OpensMeasurableSpace H]
    [MeasurableSpace Ω]
    (X : Set E) (Λ : Set H) (L : E → H → ℝ)
    (hX : IsCompact X) (hΛ : IsCompact Λ)
    (hL : ContinuousOn (fun p : E × H => L p.1 p.2) (X ×ˢ Λ))
    (xbar : Ω → E) (lambar : Ω → H)
    (hx : Measurable xbar) (hlam : Measurable lambar)
    (hxmem : ∀ ω, xbar ω ∈ X)
    (hlammem : ∀ ω, lambar ω ∈ Λ) :
    Measurable (fun ω => restrictedGap X Λ L (xbar ω) (lambar ω)) := by
  let xsub : Ω → X := fun ω => ⟨xbar ω, hxmem ω⟩
  let lamsub : Ω → Λ := fun ω => ⟨lambar ω, hlammem ω⟩
  have hxsub : Measurable xsub := hx.subtype_mk
  have hlamsub : Measurable lamsub := hlam.subtype_mk
  have hcont := restrictedGap_on_subtypes_continuous X Λ L hX hΛ hL
  exact hcont.measurable.comp (hxsub.prodMk hlamsub)

theorem restrictedGap_measurable_fin_average_of_continuousOn
    {Ω : Type*} [MeasurableSpace Ω] {T p q : ℕ}
    (X : Set (Fin p → ℝ)) (Λ : Set (Fin q → ℝ))
    (L : (Fin p → ℝ) → (Fin q → ℝ) → ℝ)
    (hX : IsCompact X) (hΛ : IsCompact Λ)
    (hL : ContinuousOn
      (fun a : (Fin p → ℝ) × (Fin q → ℝ) => L a.1 a.2)
      (X ×ˢ Λ))
    (x : Fin T → Ω → Fin p → ℝ)
    (lam : Fin T → Ω → Fin q → ℝ)
    (hx : ∀ t, Measurable (x t))
    (hlam : ∀ t, Measurable (lam t))
    (hxavg : ∀ ω, average (fun t => x t ω) ∈ X)
    (hlamavg : ∀ ω, average (fun t => lam t ω) ∈ Λ) :
    Measurable (fun ω => restrictedGap X Λ L
      (average (fun t => x t ω))
      (average (fun t => lam t ω))) := by
  have hxmeas : Measurable (fun ω => average (fun t => x t ω)) := by
    change Measurable (fun ω => ∑ t : Fin T, (1 / (T : ℝ)) • x t ω)
    exact Finset.measurable_sum Finset.univ
      (fun t _ => by simpa only [Pi.smul_apply] using
        (hx t).const_smul (1 / (T : ℝ)))
  have hlammeas : Measurable (fun ω => average (fun t => lam t ω)) := by
    change Measurable (fun ω => ∑ t : Fin T, (1 / (T : ℝ)) • lam t ω)
    exact Finset.measurable_sum Finset.univ
      (fun t _ => by simpa only [Pi.smul_apply] using
        (hlam t).const_smul (1 / (T : ℝ)))
  exact restrictedGap_measurable_of_continuousOn X Λ L hX hΛ hL
    _ _ hxmeas hlammeas hxavg hlamavg

end IndirectMultipliers.RestrictedGapContinuousOn
