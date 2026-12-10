import IndirectMultipliers.StochasticGap
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

/-! Measurability of the compact-comparator linearized supremum. -/

namespace IndirectMultipliers.LinearizedSupMeasurability

open MeasureTheory
open IndirectMultipliers.ProjectedRegret
open IndirectMultipliers.StochasticGap

private abbrev Parameter (T d : ℕ) :=
  (Fin T → Fin d → ℝ) × (Fin T → Fin d → ℝ)

private def comparatorValue {T d : ℕ}
    (p : Parameter T d) (u : Fin d → ℝ) : ℝ :=
  ∑ t : Fin T, dot (p.1 t) (fun i => p.2 t i - u i)

private theorem comparatorValue_continuous {T d : ℕ} :
    Continuous (Function.uncurry (comparatorValue (T := T) (d := d))) := by
  unfold Function.uncurry comparatorValue dot
  fun_prop

/-- A continuous encoding sends the compact primal-dual comparator product
onto a compact set of vector comparators. -/
theorem encoded_comparator_compact
    {E H : Type*} [TopologicalSpace E] [TopologicalSpace H]
    {d : ℕ} (X : Set E) (Λ : Set H)
    (hX : IsCompact X) (hΛ : IsCompact Λ)
    (encode : E → H → Fin d → ℝ)
    (hencode : Continuous (Function.uncurry encode))
    (Z : Set (Fin d → ℝ))
    (hZ : Z = {w | ∃ u ∈ X, ∃ v ∈ Λ, w = encode u v}) :
    IsCompact Z := by
  have himage : Z = Function.uncurry encode '' (X ×ˢ Λ) := by
    ext w
    rw [hZ]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      exact ⟨u, hu, v, hv, rfl⟩
  rw [himage]
  exact (hX.prod hΛ).image hencode

/-- Compactness and coordinatewise almost-everywhere measurability make the
linearized supremum almost-everywhere strongly measurable. -/
theorem linearizedSup_aestronglyMeasurable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {T d : ℕ} (Z : Set (Fin d → ℝ)) (hZ : IsCompact Z)
    (F z : Fin T → Ω → Fin d → ℝ)
    (hF : ∀ t i, AEStronglyMeasurable (fun ω => F t ω i) μ)
    (hz : ∀ t i, AEStronglyMeasurable (fun ω => z t ω i) μ) :
    AEStronglyMeasurable (linearizedSup Z F z) μ := by
  let p : Ω → Parameter T d := fun ω =>
    (fun t i => F t ω i, fun t i => z t ω i)
  have hp : AEMeasurable p μ := by
    apply AEMeasurable.prodMk
    · apply aemeasurable_pi_lambda
      intro t
      apply aemeasurable_pi_lambda
      intro i
      exact (hF t i).aemeasurable
    · apply aemeasurable_pi_lambda
      intro t
      apply aemeasurable_pi_lambda
      intro i
      exact (hz t i).aemeasurable
  have hcont : Continuous (fun p : Parameter T d =>
      sSup (comparatorValue p '' Z)) :=
    hZ.continuous_sSup comparatorValue_continuous
  have hsup : AEMeasurable (fun ω =>
      sSup (comparatorValue (p ω) '' Z)) μ :=
    hcont.measurable.comp_aemeasurable hp
  have heq : (fun ω => sSup (comparatorValue (p ω) '' Z)) =
      linearizedSup Z F z := by
    funext ω
    rfl
  rw [← heq]
  exact hsup.aestronglyMeasurable

/-- The exact oracle decomposition and predictable iterates provide the
coordinate measurability needed for the compact-supremum theorem. -/
theorem encoded_linearizedSup_aestronglyMeasurable
    {E H Ω : Type*} [TopologicalSpace E] [TopologicalSpace H]
    [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    {T d : ℕ} (X : Set E) (Λ : Set H)
    (hX : IsCompact X) (hΛ : IsCompact Λ)
    (encode : E → H → Fin d → ℝ)
    (hencode : Continuous (Function.uncurry encode))
    (Z : Set (Fin d → ℝ))
    (hZ : Z = {w | ∃ u ∈ X, ∃ v ∈ Λ, w = encode u v})
    (z₀ : Fin d → ℝ)
    (m : Fin T → MeasurableSpace Ω) (hm : ∀ t, m t ≤ m₀)
    (F Fhat b ξ z : Fin T → Ω → Fin d → ℝ)
    (horacle : ∀ t ω i,
      Fhat t ω i = F t ω i + b t ω i + ξ t ω i)
    (hFhat : ∀ t i,
      AEStronglyMeasurable (fun ω => Fhat t ω i) μ)
    (hb : ∀ t i,
      AEStronglyMeasurable (fun ω => b t ω i) μ)
    (hξ : ∀ t i,
      AEStronglyMeasurable (fun ω => ξ t ω i) μ)
    (hpred : ∀ t i, StronglyMeasurable[m t]
      (fun ω => z t ω i - z₀ i)) :
    AEStronglyMeasurable (linearizedSup Z F z) μ := by
  have hF : ∀ t i,
      AEStronglyMeasurable (fun ω => F t ω i) μ := by
    intro t i
    have heq : (fun ω => F t ω i) =
        (fun ω => Fhat t ω i - b t ω i - ξ t ω i) := by
      funext ω
      rw [horacle t ω i]
      ring
    rw [heq]
    exact ((hFhat t i).sub (hb t i)).sub (hξ t i)
  have hz : ∀ t i,
      AEStronglyMeasurable (fun ω => z t ω i) μ := by
    intro t i
    have heq : (fun ω => z t ω i) =
        (fun ω => (z t ω i - z₀ i) + z₀ i) := by
      funext ω
      ring
    rw [heq]
    exact ((hpred t i).mono (hm t)).aestronglyMeasurable.add
      aestronglyMeasurable_const
  exact linearizedSup_aestronglyMeasurable μ Z
    (encoded_comparator_compact X Λ hX hΛ encode hencode Z hZ)
    F z hF hz

end IndirectMultipliers.LinearizedSupMeasurability
