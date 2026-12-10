import IndirectMultipliers.PoissonSeries

/-! Extract the paper's coefficientwise compound-Poisson series from its
faithful matrix representation. -/

namespace IndirectMultipliers

open scoped Topology

section FiniteConvolutionSeries

variable {S : Type*} [Fintype S] [DecidableEq S] [CommMonoid S]

theorem finite_convolution_poisson_coefficients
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
    (t : ℝ) (ht : 0 ≤ t) (s : S) :
    μ t s = Real.exp (-(t * κ)) *
      (∑' n : ℕ, (((t * κ) ^ n) / (n.factorial : ℝ)) *
        ((signedGenerator ν) ^ n) s) := by
  letI : SeminormedRing (Matrix S S ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  let c : ℝ := t * κ
  let N : SignedLaw S := signedGenerator ν
  let A : Matrix S S ℝ := convolutionMatrix N
  let term : ℕ → Matrix S S ℝ :=
    fun n => ((c ^ n) / (n.factorial : ℝ)) • A ^ n
  have hsum : Summable term := by
    have hexp := NormedSpace.expSeries_summable' (𝕂 := ℝ) (c • A)
    convert hexp using 1
    funext n
    simp only [term, smul_pow, smul_smul, div_eq_mul_inv]
    congr 1
    ring
  have hsum_s : Summable (fun n => term n s) :=
    (Pi.summable.mp hsum) s
  have hterm (n : ℕ) : term n s 1 =
      ((c ^ n) / (n.factorial : ℝ)) * (N ^ n) s := by
    have hp : A ^ n = convolutionMatrix (N ^ n) := by
      exact (map_pow (convolutionMatrix (S := S)) N n).symm
    simp [term, hp, convolutionMatrix_identity_column]
  have hmatrix := congrArg (fun M : Matrix S S ℝ => M s 1)
    (finite_convolution_matrix_poisson_series μ hcoeff hzero hsemigroup
      G ν κ hderiv hG t ht)
  change (convolutionMatrix (μ t)) s 1 =
    ((Real.exp (-(t * κ))) •
      (∑' n : ℕ, (((t * κ) ^ n) / (n.factorial : ℝ)) •
        (convolutionMatrix (signedGenerator ν)) ^ n)) s 1 at hmatrix
  rw [convolutionMatrix_identity_column] at hmatrix
  change μ t s = Real.exp (-c) * (∑' n : ℕ, term n) s 1 at hmatrix
  rw [tsum_apply hsum, tsum_apply hsum_s] at hmatrix
  simp_rw [hterm] at hmatrix
  exact hmatrix

/-- Every continuous probability convolution semigroup on a finite commutative
monoid has the coefficientwise compound-Poisson representation displayed in
the manuscript. The zero-rate case uses the identity point mass as `ν`. -/
theorem continuous_convolution_poisson_classification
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
      ∀ t : ℝ, 0 ≤ t → ∀ s : S,
        μ t s = Real.exp (-(t * κ)) *
          (∑' n : ℕ, (((t * κ) ^ n) / (n.factorial : ℝ)) *
            ((signedGenerator ν) ^ n) s) := by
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
    · intro t ht s
      apply finite_convolution_poisson_coefficients μ hcoeff hzero hsemigroup
        G ν 0 hderiv ?_ t ht s
      intro a
      simp [hGzero]
  · refine ⟨κ, hκpos.le, ν, hνnonneg, hνsum, ?_, ?_⟩
    · intro _
      exact hνone
    · intro t ht s
      exact finite_convolution_poisson_coefficients μ hcoeff hzero hsemigroup
        G ν κ hderiv hG t ht s

end FiniteConvolutionSeries

end IndirectMultipliers
