import IndirectMultipliers.SemigroupClassification
import IndirectMultipliers.SemigroupGenerator
import Mathlib.Analysis.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
Faithful finite-dimensional matrix representation of a signed convolution law.
This provides a normed algebra target for the continuous-semigroup generator
theorem, without imposing a norm instance on `MonoidAlgebra` itself.
-/

namespace IndirectMultipliers

open Filter
open scoped Topology

section FiniteMatrix

variable {S : Type*} [Fintype S] [DecidableEq S] [CommMonoid S]

noncomputable def signedLawBasis : Basis S ℝ (SignedLaw S) :=
  Finsupp.basisSingleOne

noncomputable def convolutionMatrix : SignedLaw S →ₐ[ℝ] Matrix S S ℝ :=
  Algebra.leftMulMatrix signedLawBasis

theorem convolutionMatrix_one :
    convolutionMatrix (1 : SignedLaw S) = 1 := map_one _

theorem convolutionMatrix_mul (μ ν : SignedLaw S) :
    convolutionMatrix (μ * ν) = convolutionMatrix μ * convolutionMatrix ν :=
  map_mul _ _ _

theorem convolutionMatrix_identity_column (μ : SignedLaw S) (s : S) :
    convolutionMatrix μ s 1 = μ s := by
  rw [convolutionMatrix, Algebra.leftMulMatrix_eq_repr_mul]
  change (μ * pointMass (1 : S)) s = μ s
  rw [pointMass_one, mul_one]

theorem convolutionMatrix_injective :
    Function.Injective (convolutionMatrix (S := S)) := by
  intro μ ν h
  apply Finsupp.ext
  intro s
  have hs := congrArg (fun M : Matrix S S ℝ => M s 1) h
  simpa only [convolutionMatrix_identity_column] using hs

omit [DecidableEq S] in
theorem signedLaw_eq_sum_pointMass (μ : SignedLaw S) :
    μ = ∑ s : S, (μ s) • pointMass s := by
  classical
  have hs (s : S) :
      (μ s) • pointMass s = (Finsupp.single s (μ s) : SignedLaw S) := by
    simp [pointMass]
  simp_rw [hs]
  exact (Finsupp.univ_sum_single μ).symm

theorem convolutionMatrix_eq_sum (μ : SignedLaw S) :
    convolutionMatrix μ =
      ∑ s : S, (μ s) • convolutionMatrix (pointMass s) := by
  conv_lhs => rw [signedLaw_eq_sum_pointMass μ]
  simp only [map_sum, map_smul]

noncomputable def signedGenerator (G : S → ℝ) : SignedLaw S :=
  ∑ s : S, (G s) • pointMass s

theorem convolutionMatrix_generator_limit
    (μ : ℝ → SignedLaw S) (G : S → ℝ)
    (hG : ∀ s : S, Tendsto
      (fun t : ℝ => (μ t s - μ 0 s) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (G s))) :
    Tendsto
      (fun t : ℝ => t⁻¹ •
        (convolutionMatrix (μ t) - convolutionMatrix (μ 0)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (convolutionMatrix (signedGenerator G))) := by
  have hterm (s : S) : Tendsto
      (fun t : ℝ => ((μ t s - μ 0 s) / t) •
        convolutionMatrix (pointMass s))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((G s) • convolutionMatrix (pointMass s))) :=
    (hG s).smul_const _
  have hsum := tendsto_finset_sum (Finset.univ : Finset S)
    (fun s _ => hterm s)
  have hpoint (t : ℝ) :
      t⁻¹ • (convolutionMatrix (μ t) - convolutionMatrix (μ 0)) =
        ∑ s : S, ((μ t s - μ 0 s) / t) •
          convolutionMatrix (pointMass s) := by
    rw [convolutionMatrix_eq_sum (μ t), convolutionMatrix_eq_sum (μ 0)]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_smul]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [smul_smul, div_eq_mul_inv]
    rw [mul_comm]
  convert hsum using 1
  · funext t
    exact hpoint t
  · simp only [signedGenerator, map_sum, map_smul]

theorem convolutionMatrix_continuousOn
    (μ : ℝ → SignedLaw S)
    (hcoeff : ∀ s : S, ContinuousOn (fun t => μ t s) (Set.Ici 0)) :
    ContinuousOn (fun t => convolutionMatrix (μ t)) (Set.Ici 0) := by
  have hsum : ContinuousOn
      (fun t : ℝ => ∑ s : S,
        (μ t s) • convolutionMatrix (pointMass s)) (Set.Ici 0) := by
    apply continuousOn_finset_sum
    intro s _
    exact (hcoeff s).smul continuousOn_const
  convert hsum using 1
  funext t
  exact convolutionMatrix_eq_sum (μ t)

theorem finite_convolution_has_right_generator
    (μ : ℝ → SignedLaw S)
    (hcoeff : ∀ s : S, ContinuousOn (fun t => μ t s) (Set.Ici 0))
    (hzero : μ 0 = pointMass (1 : S))
    (hsemigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      μ (s + t) = μ s * μ t) :
    ∃ G : S → ℝ, ∀ s : S,
      Filter.Tendsto
        (fun t : ℝ => (μ t s - μ 0 s) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (G s)) := by
  letI : SeminormedRing (Matrix S S ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  let M : ℝ → Matrix S S ℝ := fun t => convolutionMatrix (μ t)
  have hcontM : ContinuousOn M (Set.Ici 0) :=
    convolutionMatrix_continuousOn μ hcoeff
  have hzeroM : M 0 = 1 := by
    simp [M, hzero, pointMass_one, convolutionMatrix_one]
  have hsemM : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      M (s + t) = M s * M t := by
    intro s t hs ht
    simp only [M, hsemigroup s t hs ht, convolutionMatrix_mul]
  obtain ⟨H, hH⟩ := continuousOn_semigroup_has_right_generator
    M hcontM hzeroM hsemM
  refine ⟨fun s => H s 1, ?_⟩
  intro s
  have hentry : Continuous (fun B : Matrix S S ℝ => B s 1) :=
    (continuous_apply 1).comp (continuous_apply s)
  have hlim := hentry.continuousAt.tendsto.comp hH
  convert hlim using 1
  funext t
  simp only [Function.comp_apply, M, Matrix.smul_apply, Matrix.sub_apply,
    convolutionMatrix_identity_column, smul_eq_mul, div_eq_mul_inv]
  ring

theorem continuous_convolution_generator_normal_form
    (μ : ℝ → SignedLaw S)
    (hcoeff : ∀ s : S, ContinuousOn (fun t => μ t s) (Set.Ici 0))
    (hzero : μ 0 = pointMass (1 : S))
    (hprob : ∀ t : ℝ, 0 ≤ t → IsProbabilityLaw (μ t))
    (hsemigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      μ (s + t) = μ s * μ t) :
    ∃ G : S → ℝ,
      (∀ s : S, Tendsto
        (fun t : ℝ => (μ t s - μ 0 s) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (G s))) ∧
      (G = 0 ∨ ∃ κ : ℝ, 0 < κ ∧ ∃ ν : S → ℝ,
        (∀ s, 0 ≤ ν s) ∧ (∑ s : S, ν s) = 1 ∧ ν 1 = 0 ∧
        (∀ s, G s = κ * (ν s - if s = 1 then 1 else 0))) := by
  obtain ⟨G, hG⟩ := finite_convolution_has_right_generator
    μ hcoeff hzero hsemigroup
  refine ⟨G, hG, ?_⟩
  exact right_derivative_generator_normal_form μ G hzero
    (fun t ht s => (hprob t ht).1 s)
    (fun t ht => by
      simpa [totalMass, MonoidAlgebra.lift_apply, allOnes,
        Finsupp.sum_fintype] using (hprob t ht).2)
    hG

theorem finite_convolution_matrix_exponential
    (μ : ℝ → SignedLaw S)
    (hcoeff : ∀ s : S, ContinuousOn (fun t => μ t s) (Set.Ici 0))
    (hzero : μ 0 = pointMass (1 : S))
    (hsemigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      μ (s + t) = μ s * μ t) :
    ∃ H : Matrix S S ℝ, ∀ t : ℝ, 0 ≤ t →
      convolutionMatrix (μ t) = NormedSpace.exp ℝ (t • H) := by
  letI : SeminormedRing (Matrix S S ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  let M : ℝ → Matrix S S ℝ := fun t => convolutionMatrix (μ t)
  have hcontM : ContinuousOn M (Set.Ici 0) :=
    convolutionMatrix_continuousOn μ hcoeff
  have hzeroM : M 0 = 1 := by
    simp [M, hzero, pointMass_one, convolutionMatrix_one]
  have hsemM : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      M (s + t) = M s * M t := by
    intro s t hs ht
    simp only [M, hsemigroup s t hs ht, convolutionMatrix_mul]
  exact continuousOn_semigroup_exp M hcontM hzeroM hsemM

theorem finite_convolution_matrix_exp_of_coeff_generator
    (μ : ℝ → SignedLaw S)
    (hcoeff : ∀ s : S, ContinuousOn (fun t => μ t s) (Set.Ici 0))
    (hzero : μ 0 = pointMass (1 : S))
    (hsemigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      μ (s + t) = μ s * μ t)
    (G : S → ℝ)
    (hG : ∀ s : S, Tendsto
      (fun t : ℝ => (μ t s - μ 0 s) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (G s)))
    (t : ℝ) (ht : 0 ≤ t) :
    convolutionMatrix (μ t) =
      NormedSpace.exp ℝ (t • convolutionMatrix (signedGenerator G)) := by
  letI : SeminormedRing (Matrix S S ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  let M : ℝ → Matrix S S ℝ := fun u => convolutionMatrix (μ u)
  have hcontM : ContinuousOn M (Set.Ici 0) :=
    convolutionMatrix_continuousOn μ hcoeff
  have hzeroM : M 0 = 1 := by
    simp [M, hzero, pointMass_one, convolutionMatrix_one]
  have hsemM : ∀ s u : ℝ, 0 ≤ s → 0 ≤ u →
      M (s + u) = M s * M u := by
    intro s u hs hu
    simp only [M, hsemigroup s u hs hu, convolutionMatrix_mul]
  exact continuousOn_semigroup_exp_of_generator M hcontM hzeroM
    hsemM (convolutionMatrix (signedGenerator G))
    (convolutionMatrix_generator_limit μ G hG) t ht

end FiniteMatrix

end IndirectMultipliers
