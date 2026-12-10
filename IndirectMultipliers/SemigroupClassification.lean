import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Finite-state convolution algebra

For a finite commutative monoid `S`, Mathlib's `MonoidAlgebra ℝ S` represents
finite signed masses. Multiplication is convolution under the monoid operation.
This file checks its point-mass law and closure of normalized nonnegative laws.
If the family has coefficientwise right derivatives at zero, the resulting
generator has the compound-Poisson form. The remaining full converse needs a
Banach-algebra structure on finite `MonoidAlgebra` and a theorem deriving the
right derivative from continuity of a one-parameter convolution semigroup;
neither is supplied by the pinned Mathlib API here.
-/

namespace IndirectMultipliers

open scoped Topology
open Filter

section FiniteConvolution

variable {S : Type*} [Fintype S] [DecidableEq S] [CommMonoid S]

abbrev SignedLaw (S : Type*) [Monoid S] := MonoidAlgebra ℝ S

noncomputable def pointMass (s : S) : SignedLaw S := MonoidAlgebra.single s 1

omit [Fintype S] [DecidableEq S] in
theorem pointMass_mul (a b : S) :
    pointMass a * pointMass b = pointMass (a * b) := by
  simp [pointMass, MonoidAlgebra.single_mul_single]

omit [Fintype S] [DecidableEq S] in
theorem pointMass_one : pointMass (1 : S) = 1 := rfl

omit [Fintype S] [DecidableEq S] in
theorem convolution_assoc (μ ν ξ : SignedLaw S) :
    (μ * ν) * ξ = μ * (ν * ξ) := mul_assoc _ _ _

omit [Fintype S] [DecidableEq S] in
theorem convolution_comm (μ ν : SignedLaw S) : μ * ν = ν * μ := mul_comm _ _

def allOnes : S →* ℝ where
  toFun := fun _ => 1
  map_one' := rfl
  map_mul' := by intros; simp

noncomputable def totalMass : SignedLaw S →ₐ[ℝ] ℝ :=
  MonoidAlgebra.lift ℝ S ℝ allOnes

omit [Fintype S] [DecidableEq S] in
theorem totalMass_pointMass (s : S) : totalMass (pointMass s) = 1 := by
  simp [totalMass, pointMass, MonoidAlgebra.lift_single, allOnes]

omit [Fintype S] [DecidableEq S] in
theorem totalMass_convolution (μ ν : SignedLaw S) :
    totalMass (μ * ν) = totalMass μ * totalMass ν := map_mul _ _ _

def IsProbabilityLaw (μ : SignedLaw S) : Prop :=
  (∀ s : S, 0 ≤ μ s) ∧ totalMass μ = 1

omit [Fintype S] in
theorem pointMass_probability (s : S) : IsProbabilityLaw (pointMass s) := by
  constructor
  · intro x
    by_cases h : s = x
    · subst x
      simp [pointMass]
    · simp [pointMass, MonoidAlgebra.single_apply, h]
  · exact totalMass_pointMass s

omit [Fintype S] in
theorem probability_convolution (μ ν : SignedLaw S)
    (hμ : IsProbabilityLaw μ) (hν : IsProbabilityLaw ν) :
    IsProbabilityLaw (μ * ν) := by
  constructor
  · intro x
    rw [MonoidAlgebra.mul_apply]
    simp only [Finsupp.sum]
    apply Finset.sum_nonneg
    intro a ha
    apply Finset.sum_nonneg
    intro b hb
    by_cases h : a * b = x
    · simp only [h, if_pos]
      exact mul_nonneg (hμ.1 a) (hν.1 b)
    · simp [h]
  · rw [totalMass_convolution, hμ.2, hν.2, one_mul]

/- Once a differentiable convolution semigroup has a generator `G`, the
   off-identity derivatives are nonnegative and the total derivative is zero.
   The following is the exact algebraic classification of such generators. -/
theorem generator_normal_form (G : S → ℝ)
    (htotal : (∑ s : S, G s) = 0)
    (hoff : ∀ s : S, s ≠ 1 → 0 ≤ G s) :
    G = 0 ∨ ∃ κ : ℝ, 0 < κ ∧ ∃ ν : S → ℝ,
      (∀ s, 0 ≤ ν s) ∧ (∑ s : S, ν s) = 1 ∧ ν 1 = 0 ∧
      (∀ s, G s = κ * (ν s - if s = 1 then 1 else 0)) := by
  classical
  let κ : ℝ := ∑ s ∈ (Finset.univ : Finset S).erase 1, G s
  have hnonneg : ∀ s ∈ (Finset.univ : Finset S).erase 1, 0 ≤ G s := by
    intro s hs
    exact hoff s (Finset.mem_erase.mp hs).1
  have hκnonneg : 0 ≤ κ := Finset.sum_nonneg hnonneg
  have hG1 : G 1 = -κ := by
    have h := Finset.add_sum_erase (Finset.univ : Finset S) G
      (Finset.mem_univ (1 : S))
    dsimp [κ] at *
    linarith
  by_cases hκ : κ = 0
  · left
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hκ
    funext s
    by_cases hs : s = 1
    · subst s
      simp [hκ] at hG1
      exact hG1
    · exact hzero s (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩)
  · right
    have hκpos : 0 < κ := lt_of_le_of_ne hκnonneg (Ne.symm hκ)
    let ν : S → ℝ := fun s => if s = 1 then 0 else G s / κ
    have hνnonneg : ∀ s, 0 ≤ ν s := by
      intro s
      by_cases hs : s = 1
      · simp [ν, hs]
      · simp only [ν, if_neg hs]
        exact div_nonneg (hoff s hs) hκpos.le
    have hνone : ν 1 = 0 := by simp [ν]
    have hνsum : (∑ s : S, ν s) = 1 := by
      have h := Finset.add_sum_erase (Finset.univ : Finset S) ν
        (Finset.mem_univ (1 : S))
      rw [hνone, zero_add] at h
      rw [← h]
      have heq : ∑ s ∈ (Finset.univ : Finset S).erase 1, ν s =
          ∑ s ∈ (Finset.univ : Finset S).erase 1, G s / κ := by
        apply Finset.sum_congr rfl
        intro s hs
        simp [ν, (Finset.mem_erase.mp hs).1]
      rw [heq]
      calc
        (∑ s ∈ (Finset.univ : Finset S).erase 1, G s / κ) =
            (∑ s ∈ (Finset.univ : Finset S).erase 1, G s) / κ := by
              simp only [div_eq_mul_inv, Finset.sum_mul]
        _ = κ / κ := rfl
        _ = 1 := div_self hκ
    refine ⟨κ, hκpos, ν, hνnonneg, hνsum, hνone, ?_⟩
    intro s
    by_cases hs : s = 1
    · subst s
      simp [hνone, hG1]
    · simp only [ν, if_neg hs, sub_zero]
      field_simp [hκ]

omit [DecidableEq S] in
theorem right_derivative_generator_conditions
    (μ : ℝ → SignedLaw S) (G : S → ℝ)
    (hzero : μ 0 = pointMass (1 : S))
    (hnonneg : ∀ t : ℝ, 0 ≤ t → ∀ s : S, 0 ≤ μ t s)
    (hmass : ∀ t : ℝ, 0 ≤ t → (∑ s : S, μ t s) = 1)
    (hderiv : ∀ s : S,
      Tendsto (fun t : ℝ => (μ t s - μ 0 s) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (G s))) :
    (∑ s : S, G s) = 0 ∧ ∀ s : S, s ≠ 1 → 0 ≤ G s := by
  classical
  have hmass0 : (∑ s : S, μ 0 s) = 1 := hmass 0 le_rfl
  have hsumzero (t : ℝ) (ht : 0 < t) :
      (∑ s : S, (μ t s - μ 0 s) / t) = 0 := by
    calc
      (∑ s : S, (μ t s - μ 0 s) / t) =
          (∑ s : S, ((μ t) s - (μ 0) s)) / t := by
            simp only [div_eq_mul_inv, Finset.sum_mul]
      _ = ((∑ s : S, (μ t) s) - (∑ s : S, (μ 0) s)) / t := by
            rw [Finset.sum_sub_distrib]
      _ = 0 := by rw [hmass t ht.le, hmass0, sub_self, zero_div]
  have hsumlim : Tendsto (fun t : ℝ => ∑ s : S, (μ t s - μ 0 s) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ s : S, G s)) :=
    tendsto_finset_sum _ (fun s _ => hderiv s)
  have hsumzero_event : (fun t : ℝ => ∑ s : S, (μ t s - μ 0 s) / t)
      =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hsumzero t ht
  have hsumlim0 : Tendsto (fun t : ℝ => ∑ s : S, (μ t s - μ 0 s) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' hsumzero_event.symm
  constructor
  · exact tendsto_nhds_unique hsumlim hsumlim0
  · intro s hs
    have hs0 : μ 0 s = 0 := by
      rw [hzero]
      simp [pointMass, MonoidAlgebra.single_apply, hs, hs.symm]
    have hevent : (∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        0 ≤ (μ t s - μ 0 s) / t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hs0, sub_zero]
      exact div_nonneg (hnonneg t ht.le s) ht.le
    exact ge_of_tendsto (hderiv s) hevent

theorem right_derivative_generator_normal_form
    (μ : ℝ → SignedLaw S) (G : S → ℝ)
    (hzero : μ 0 = pointMass (1 : S))
    (hnonneg : ∀ t : ℝ, 0 ≤ t → ∀ s : S, 0 ≤ μ t s)
    (hmass : ∀ t : ℝ, 0 ≤ t → (∑ s : S, μ t s) = 1)
    (hderiv : ∀ s : S,
      Tendsto (fun t : ℝ => (μ t s - μ 0 s) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (G s))) :
    G = 0 ∨ ∃ κ : ℝ, 0 < κ ∧ ∃ ν : S → ℝ,
      (∀ s, 0 ≤ ν s) ∧ (∑ s : S, ν s) = 1 ∧ ν 1 = 0 ∧
      (∀ s, G s = κ * (ν s - if s = 1 then 1 else 0)) := by
  obtain ⟨htotal, hoff⟩ :=
    right_derivative_generator_conditions μ G hzero hnonneg hmass hderiv
  exact generator_normal_form G htotal hoff

end FiniteConvolution

end IndirectMultipliers
