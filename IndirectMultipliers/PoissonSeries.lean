import IndirectMultipliers.SemigroupMatrix

set_option maxHeartbeats 400000

/-! The explicit series for the exponential of a finite convolution generator. -/

namespace IndirectMultipliers

open scoped Topology

section AbstractSeries

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem exp_scalar_sub_one_series (ν : A) (c : ℝ) :
    NormedSpace.exp ℝ (c • (ν - 1)) =
      (Real.exp (-c)) •
        (∑' n : ℕ, ((c ^ n) / (n.factorial : ℝ)) • ν ^ n) := by
  have hcomm : Commute ((-c) • (1 : A)) (c • ν) := by
    change ((-c) • (1 : A)) * (c • ν) = (c • ν) * ((-c) • (1 : A))
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
    rw [mul_comm c (-c)]
  have hsplit : c • (ν - 1) = ((-c) • (1 : A)) + c • ν := by
    rw [smul_sub, neg_smul]
    abel
  calc
    NormedSpace.exp ℝ (c • (ν - 1)) =
        NormedSpace.exp ℝ (((-c) • (1 : A)) + c • ν) := congrArg _ hsplit
    _ = NormedSpace.exp ℝ ((-c) • (1 : A)) *
        NormedSpace.exp ℝ (c • ν) :=
          NormedSpace.exp_add_of_commute hcomm
    _ = (Real.exp (-c)) •
        (∑' n : ℕ, ((c ^ n) / (n.factorial : ℝ)) • ν ^ n) := by
      have hscalar : NormedSpace.exp ℝ ((-c) • (1 : A)) =
      (Real.exp (-c)) • (1 : A) := by
        rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm]
        rw [← Real.exp_eq_exp_ℝ]
        exact Algebra.algebraMap_eq_smul_one _
      rw [hscalar]
      rw [NormedSpace.exp_eq_tsum]
      simp only [smul_mul_assoc, one_mul]
      congr 1
      apply tsum_congr
      intro n
      rw [smul_pow]
      simp only [smul_smul]
      congr 1
      ring

end AbstractSeries

section FiniteSeries

variable {S : Type*} [Fintype S] [DecidableEq S] [CommMonoid S]

omit [DecidableEq S] in
theorem signedGenerator_coeff (G : S → ℝ) (s : S) :
    signedGenerator G s = G s := by
  classical
  let μ : SignedLaw S := Finsupp.equivFunOnFinite.symm G
  have hμ : ∀ x, μ x = G x := fun _ => rfl
  have hsum := signedLaw_eq_sum_pointMass μ
  simp_rw [hμ] at hsum
  have h : signedGenerator G = μ := hsum.symm
  rw [h]
  exact hμ s

theorem signedGenerator_normal_form (G ν : S → ℝ) (κ : ℝ)
    (hG : ∀ s, G s = κ * (ν s - if s = 1 then 1 else 0)) :
    signedGenerator G = κ • (signedGenerator ν - 1) := by
  apply Finsupp.ext
  intro s
  rw [signedGenerator_coeff, Algebra.smul_def]
  rw [hG s]
  change κ * (ν s - if s = 1 then 1 else 0) =
    ((MonoidAlgebra.single (1 : S) κ : SignedLaw S) *
      (signedGenerator ν - 1)) s
  rw [MonoidAlgebra.single_one_mul_apply, Finsupp.sub_apply,
    signedGenerator_coeff]
  simp [MonoidAlgebra.one_def, Finsupp.single_apply, eq_comm]

theorem finite_convolution_matrix_poisson_series
    (μ : ℝ → SignedLaw S)
    (hcoeff : ∀ s : S, ContinuousOn (fun t => μ t s) (Set.Ici 0))
    (hzero : μ 0 = pointMass (1 : S))
    (hsemigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      μ (s + t) = μ s * μ t)
    (G ν : S → ℝ) (κ : ℝ)
    (hderiv : ∀ s : S, Filter.Tendsto
      (fun t : ℝ => (μ t s - μ 0 s) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (G s)))
    (hG : ∀ s, G s = κ * (ν s - if s = 1 then 1 else 0))
    (t : ℝ) (ht : 0 ≤ t) :
    convolutionMatrix (μ t) =
      (Real.exp (-(t * κ))) •
        (∑' n : ℕ, (((t * κ) ^ n) / (n.factorial : ℝ)) •
          (convolutionMatrix (signedGenerator ν)) ^ n) := by
  letI : SeminormedRing (Matrix S S ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  rw [finite_convolution_matrix_exp_of_coeff_generator μ hcoeff hzero hsemigroup
    G hderiv t ht]
  rw [signedGenerator_normal_form G ν κ hG]
  simp only [map_smul, map_sub, map_one, smul_smul]
  exact exp_scalar_sub_one_series (convolutionMatrix (signedGenerator ν)) (t * κ)

theorem continuous_convolution_matrix_poisson_classification
    (μ : ℝ → SignedLaw S)
    (hcoeff : ∀ s : S, ContinuousOn (fun t => μ t s) (Set.Ici 0))
    (hzero : μ 0 = pointMass (1 : S))
    (hprob : ∀ t : ℝ, 0 ≤ t → IsProbabilityLaw (μ t))
    (hsemigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      μ (s + t) = μ s * μ t) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∃ ν : S → ℝ,
      (∀ s, 0 ≤ ν s) ∧
      (∑ s : S, ν s) = 1 ∧
      (0 < κ → ν 1 = 0) ∧
      ∀ t : ℝ, 0 ≤ t →
        convolutionMatrix (μ t) =
          (Real.exp (-(t * κ))) •
            (∑' n : ℕ, (((t * κ) ^ n) / (n.factorial : ℝ)) •
              (convolutionMatrix (signedGenerator ν)) ^ n) := by
  classical
  obtain ⟨G, hderiv, hnormal⟩ :=
    continuous_convolution_generator_normal_form μ hcoeff hzero hprob hsemigroup
  rcases hnormal with hGzero | ⟨κ, hκpos, ν, hνnonneg, hνsum, hνone, hG⟩
  · let ν : S → ℝ := fun s => if s = 1 then 1 else 0
    refine ⟨0, le_rfl, ν, ?_, ?_, ?_, ?_⟩
    · intro s
      by_cases hs : s = 1 <;> simp [ν, hs]
    · simp [ν]
    · intro h
      exact False.elim (lt_irrefl _ h)
    · intro t ht
      apply finite_convolution_matrix_poisson_series μ hcoeff hzero hsemigroup
        G ν 0 hderiv ?_ t ht
      intro s
      simp [hGzero]
  · refine ⟨κ, hκpos.le, ν, hνnonneg, hνsum, ?_, ?_⟩
    · intro _
      exact hνone
    · intro t ht
      exact finite_convolution_matrix_poisson_series μ hcoeff hzero hsemigroup
        G ν κ hderiv hG t ht

end FiniteSeries

end IndirectMultipliers
