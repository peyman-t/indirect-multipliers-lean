import IndirectMultipliers.BinaryOracleBudget

/-! Conditional version of the binary oracle second-moment budget. -/

namespace IndirectMultipliers.BinaryOracleConditional

open MeasureTheory
open IndirectMultipliers.ProjectedRegret
open IndirectMultipliers.BinaryOracleBudget

theorem condExp_affine {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (f : Ω → ℝ) (hf : Integrable f μ) (a b c : ℝ) :
    μ[(fun ω => a + b * f ω + c)|m] =ᵐ[μ]
      (fun ω => a + b * μ[f|m] ω + c) := by
  have hA : Integrable (fun _ : Ω => a) μ := integrable_const _
  have hB : Integrable (fun ω => b * f ω) μ := hf.const_mul b
  have hC : Integrable (fun _ : Ω => c) μ := integrable_const _
  have heq : (fun ω => a + b * f ω + c) =
      ((fun _ : Ω => a) + (fun ω => b * f ω)) + (fun _ : Ω => c) := rfl
  rw [heq]
  have hsum₂ := condExp_add (hA.add hB) hC m
  have hsum₁ := condExp_add hA hB m
  have hscale := condExp_smul (μ := μ) b f m
  have hconstA := condExp_const (μ := μ) hm a
  have hconstC := condExp_const (μ := μ) hm c
  exact (hsum₂.and (hsum₁.and hscale)).mono (fun ω h => by
    have h₂ := h.1
    have h₁ := h.2.1
    have hs := h.2.2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₂ h₁ hs
    simp only [hconstA, hconstC] at h₂ h₁
    have hfun : b • f = (fun ω => b * f ω) := by
      funext ω
      simp [Pi.smul_apply]
    rw [hfun] at hs
    rw [h₂, h₁, hs])

/-- Conditional coordinate second moments imply the manuscript's oracle
budget. Coordinate independence is not assumed. -/
theorem conditional_oracle_second_moment
    {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    {d r : ℕ} (grad Y : Ω → Fin d → ℝ) (g : Ω → Fin r → ℝ)
    (H Q β C : ℝ)
    (hFint : Integrable
      (fun ω => sqNorm (Fin.append (fun i => -grad ω i + Y ω i)
        (fun j => -g ω j))) μ)
    (hYint : ∀ i, Integrable (fun ω => (Y ω i)^2) μ)
    (hgrad : ∀ ω, sqNorm (grad ω) ≤ H^2)
    (hg : ∀ ω, sqNorm (g ω) ≤ C^2)
    (hYcond : ∀ i, ∀ᵐ ω ∂μ,
      μ[(fun ω => (Y ω i)^2)|m] ω ≤
        Q^2 + Real.pi^2 / (6 * β^2)) :
    ∀ᵐ ω ∂μ,
      μ[(fun ω => sqNorm (Fin.append
        (fun i => -grad ω i + Y ω i)
        (fun j => -g ω j)))|m] ω ≤
      2 * H^2 + 2 * (d : ℝ) * Q^2 +
        (d : ℝ) * Real.pi^2 / (3 * β^2) + C^2 := by
  have hYint' : Integrable (fun ω => sqNorm (Y ω)) μ :=
    by
      unfold sqNorm
      exact integrable_finset_sum _ (fun i _ => hYint i)
  have hYcond' : ∀ᵐ ω ∂μ,
      μ[(fun ω => sqNorm (Y ω))|m] ω ≤
        (d : ℝ) * (Q^2 + Real.pi^2 / (6 * β^2)) := by
    have hsum := condExp_finset_sum (s := Finset.univ)
      (f := fun i ω => (Y ω i)^2) (fun i _ => hYint i) m
    have hleft : (∑ i : Fin d, fun ω => (Y ω i)^2) =
        (fun ω => sqNorm (Y ω)) := by
      funext ω
      simp only [Finset.sum_apply, sqNorm]
    have hright : (∑ i : Fin d, μ[(fun ω => (Y ω i)^2)|m]) =
        (fun ω => ∑ i : Fin d, μ[(fun ω => (Y ω i)^2)|m] ω) := by
      funext ω
      simp only [Finset.sum_apply]
    have hsum' : μ[(fun ω => sqNorm (Y ω))|m] =ᵐ[μ]
        (fun ω => ∑ i : Fin d, μ[(fun ω => (Y ω i)^2)|m] ω) := by
      simpa only [hleft, hright] using hsum
    have hcoord : ∀ᵐ ω ∂μ, ∀ i : Fin d,
        μ[(fun ω => (Y ω i)^2)|m] ω ≤
          Q^2 + Real.pi^2 / (6 * β^2) := by
      simpa using ((Finset.eventually_all (Finset.univ : Finset (Fin d))).2
        (fun i _ => hYcond i))
    exact (hsum'.and hcoord).mono (fun ω h => by
      rw [h.1]
      calc
        (∑ i : Fin d, μ[(fun ω => (Y ω i)^2)|m] ω) ≤
            ∑ _i : Fin d, (Q^2 + Real.pi^2 / (6 * β^2)) :=
          Finset.sum_le_sum (fun i _ => h.2 i)
        _ = (d : ℝ) * (Q^2 + Real.pi^2 / (6 * β^2)) := by simp; ring)
  have hpoint (ω : Ω) :
      sqNorm (Fin.append (fun i => -grad ω i + Y ω i)
        (fun j => -g ω j)) ≤
      2 * H^2 + 2 * sqNorm (Y ω) + C^2 := by
    rw [sqNorm_append]
    have hneggrad : sqNorm (fun i => -grad ω i) = sqNorm (grad ω) := by
      unfold sqNorm
      simp
    have hnegg : sqNorm (fun j => -g ω j) = sqNorm (g ω) := by
      unfold sqNorm
      simp
    rw [hnegg]
    have ha := sqNorm_add_le (fun i => -grad ω i) (Y ω)
    rw [hneggrad] at ha
    linarith [hgrad ω, hg ω]
  have hRint : Integrable
      (fun ω => 2 * H^2 + 2 * sqNorm (Y ω) + C^2) μ :=
    ((integrable_const (2 * H^2)).add (hYint'.const_mul 2)).add
      (integrable_const (C^2))
  have hmono := condExp_mono (m := m) hFint hRint
    (Filter.Eventually.of_forall hpoint)
  have hAff := condExp_affine (m₀ := m₀) (μ := μ) (m := m) hm
    (fun ω => sqNorm (Y ω))
    hYint' (2 * H^2) 2 (C^2)
  exact (hmono.and (hAff.and hYcond')).mono (fun ω h => by
    have htrans :
        μ[(fun ω => sqNorm (Fin.append
          (fun i => -grad ω i + Y ω i)
          (fun j => -g ω j)))|m] ω ≤
        2 * H^2 + 2 * μ[(fun ω => sqNorm (Y ω))|m] ω + C^2 :=
      h.1.trans_eq h.2.1
    calc
      _ ≤ 2 * H^2 + 2 * μ[(fun ω => sqNorm (Y ω))|m] ω + C^2 := htrans
      _ ≤ 2 * H^2 + 2 * (d : ℝ) *
          (Q^2 + Real.pi^2 / (6 * β^2)) + C^2 := by
        linarith [h.2.2]
      _ = 2 * H^2 + 2 * (d : ℝ) * Q^2 +
          (d : ℝ) * Real.pi^2 / (3 * β^2) + C^2 := by ring)

end IndirectMultipliers.BinaryOracleConditional
