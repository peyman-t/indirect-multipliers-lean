import IndirectMultipliers.PrimalDual
import Mathlib.Topology.Order.Compact

/-! Attainment of the finite-dimensional primal optimum. -/

namespace IndirectMultipliers.PrimalOptimum

def feasibleSet {E : Type*} {m : ℕ}
    (X : Set E) (g : E → Fin m → ℝ) : Set E :=
  {x | x ∈ X ∧ ∀ r, g x r ≤ 0}

theorem feasibleSet_compact
    {E : Type*} [TopologicalSpace E] [T2Space E] {m : ℕ}
    (X : Set E) (hX : IsCompact X)
    (g : E → Fin m → ℝ)
    (hg : ∀ r, ContinuousOn (fun x => g x r) X) :
    IsCompact (feasibleSet X g) := by
  have hclosed : IsClosed (feasibleSet X g) := by
    have heq : feasibleSet X g =
        X ∩ ⋂ r : Fin m, {x : E | x ∈ X ∧ g x r ≤ 0} := by
      ext x
      simp only [feasibleSet, Set.mem_setOf_eq, Set.mem_inter_iff,
        Set.mem_iInter]
      constructor
      · rintro ⟨hx, hgx⟩
        exact ⟨hx, fun r => ⟨hx, hgx r⟩⟩
      · rintro ⟨hx, hgx⟩
        exact ⟨hx, fun r => (hgx r).2⟩
    rw [heq]
    exact hX.isClosed.inter <|
      isClosed_iInter (fun r => hX.isClosed.isClosed_le (hg r) continuousOn_const)
  exact hX.of_isClosed_subset hclosed (fun x hx => hx.1)

/-- Compactness and continuity produce a feasible utility maximizer whenever
a feasible point is supplied (in particular, by strict Slater). -/
theorem exists_primal_optimum
    {E : Type*} [TopologicalSpace E] [T2Space E] {m : ℕ}
    (X : Set E) (hX : IsCompact X)
    (U : E → ℝ) (hU : ContinuousOn U X)
    (g : E → Fin m → ℝ)
    (hg : ∀ r, ContinuousOn (fun x => g x r) X)
    (x₀ : E) (hx₀ : x₀ ∈ X)
    (hfeas₀ : ∀ r, g x₀ r ≤ 0) :
    ∃ xstar ∈ X, (∀ r, g xstar r ≤ 0) ∧
      ∀ x ∈ X, (∀ r, g x r ≤ 0) → U x ≤ U xstar := by
  have hcompact := feasibleSet_compact X hX g hg
  have hne : (feasibleSet X g).Nonempty :=
    ⟨x₀, hx₀, hfeas₀⟩
  have hUfeas : ContinuousOn U (feasibleSet X g) :=
    hU.mono (fun x hx => hx.1)
  rcases hcompact.exists_isMaxOn hne hUfeas with
    ⟨xstar, ⟨hxstar, hfeasstar⟩, hmax⟩
  exact ⟨xstar, hxstar, hfeasstar,
    fun x hx hfeas => hmax ⟨hx, hfeas⟩⟩

end IndirectMultipliers.PrimalOptimum
