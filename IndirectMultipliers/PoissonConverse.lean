import IndirectMultipliers.PoissonSeries

/-! A converse at the matrix level for the explicit compound-Poisson series. -/

namespace IndirectMultipliers

open scoped Topology

section MatrixConverse

variable {S : Type*} [Fintype S] [DecidableEq S] [CommMonoid S]

omit [DecidableEq S] in
theorem signedGenerator_probability (ν : S → ℝ)
    (hνnonneg : ∀ s, 0 ≤ ν s) (hνsum : (∑ s : S, ν s) = 1) :
    IsProbabilityLaw (signedGenerator ν) := by
  constructor
  · intro s
    rw [signedGenerator_coeff]
    exact hνnonneg s
  · simpa [totalMass, MonoidAlgebra.lift_apply, allOnes,
      Finsupp.sum_fintype, signedGenerator_coeff] using hνsum

omit [Fintype S] in
theorem probability_power (ν : SignedLaw S) (hν : IsProbabilityLaw ν)
    (n : ℕ) : IsProbabilityLaw (ν ^ n) := by
  induction n with
  | zero =>
      simpa [pointMass_one] using pointMass_probability (S := S) (1 : S)
  | succ n ih =>
      simpa [pow_succ] using probability_convolution (ν ^ n) ν ih hν

theorem poisson_weights_tsum_eq_exp (c : ℝ) :
    (∑' n : ℕ, c ^ n / (n.factorial : ℝ)) = Real.exp c := by
  rw [Real.exp_eq_exp_ℝ]
  rw [NormedSpace.exp_eq_tsum]
  apply tsum_congr
  intro n
  simp [smul_eq_mul, div_eq_mul_inv]
  ring

noncomputable def matrixFirstColumnLaw (M : Matrix S S ℝ) : SignedLaw S :=
  Finsupp.equivFunOnFinite.symm (fun s => M s 1)

omit [DecidableEq S] in
theorem matrixFirstColumnLaw_coeff (M : Matrix S S ℝ) (s : S) :
    matrixFirstColumnLaw M s = M s 1 := rfl

theorem convolutionMatrix_entry (μ : SignedLaw S) (i j : S) :
    convolutionMatrix μ i j = (μ * pointMass j) i := by
  rw [convolutionMatrix, Algebra.leftMulMatrix_eq_repr_mul]
  rfl

theorem convolutionMatrix_of_commutes (M : Matrix S S ℝ)
    (hcomm : ∀ j : S, Commute M (convolutionMatrix (pointMass j))) :
    convolutionMatrix (matrixFirstColumnLaw M) = M := by
  ext i j
  let μ : SignedLaw S := matrixFirstColumnLaw M
  let B : Matrix S S ℝ := convolutionMatrix (pointMass j)
  have hfirst (k : S) : (convolutionMatrix μ) k 1 = M k 1 := by
    rw [convolutionMatrix_identity_column, matrixFirstColumnLaw_coeff]
  have hcol : (M * B) i 1 = M i j := by
    simp [Matrix.mul_apply, B, convolutionMatrix_identity_column,
      pointMass, Finsupp.single_apply]
  have hswap : (B * M) i 1 = (B * convolutionMatrix μ) i 1 := by
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [hfirst k]
  have hconv : (B * convolutionMatrix μ) i 1 =
      (convolutionMatrix μ) i j := by
    rw [← convolutionMatrix_mul]
    rw [convolutionMatrix_identity_column, convolutionMatrix_entry]
    rw [mul_comm (pointMass j) μ]
  calc
    (convolutionMatrix μ) i j = (B * convolutionMatrix μ) i 1 := hconv.symm
    _ = (B * M) i 1 := hswap.symm
    _ = (M * B) i 1 := congrArg (fun X : Matrix S S ℝ => X i 1) (hcomm j).eq.symm
    _ = M i j := hcol

noncomputable def poissonMatrix (κ : ℝ) (ν : S → ℝ) (t : ℝ) :
    Matrix S S ℝ :=
  (Real.exp (-(t * κ))) •
    (∑' n : ℕ, (((t * κ) ^ n) / (n.factorial : ℝ)) •
      (convolutionMatrix (signedGenerator ν)) ^ n)

theorem poissonMatrix_exp (κ : ℝ) (ν : S → ℝ) (t : ℝ) :
    poissonMatrix κ ν t =
      NormedSpace.exp ℝ ((t * κ) •
        (convolutionMatrix (signedGenerator ν) - 1)) := by
  letI : SeminormedRing (Matrix S S ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  exact (exp_scalar_sub_one_series
    (convolutionMatrix (signedGenerator ν)) (t * κ)).symm

theorem poissonMatrix_commutes_pointMass (κ : ℝ) (ν : S → ℝ)
    (t : ℝ) (j : S) :
    Commute (poissonMatrix κ ν t) (convolutionMatrix (pointMass j)) := by
  letI : SeminormedRing (Matrix S S ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  let B : Matrix S S ℝ := convolutionMatrix (pointMass j)
  have hN : Commute (convolutionMatrix (signedGenerator ν)) B := by
    change convolutionMatrix (signedGenerator ν) * B =
      B * convolutionMatrix (signedGenerator ν)
    dsimp [B]
    rw [← convolutionMatrix_mul, ← convolutionMatrix_mul]
    rw [mul_comm (signedGenerator ν) (pointMass j)]
  have hH : Commute (convolutionMatrix (signedGenerator ν) - 1) B :=
    hN.sub_left (Commute.one_left B)
  rw [poissonMatrix_exp]
  exact (hH.smul_left (t * κ)).exp_left ℝ

theorem poissonMatrix_in_convolution_image (κ : ℝ) (ν : S → ℝ)
    (t : ℝ) :
    convolutionMatrix (matrixFirstColumnLaw (poissonMatrix κ ν t)) =
      poissonMatrix κ ν t := by
  apply convolutionMatrix_of_commutes
  intro j
  exact poissonMatrix_commutes_pointMass κ ν t j

theorem poissonMatrix_zero (κ : ℝ) (ν : S → ℝ) :
    poissonMatrix κ ν 0 = 1 := by
  letI : SeminormedRing (Matrix S S ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  rw [poissonMatrix_exp]
  simp

theorem poissonMatrix_add (κ : ℝ) (ν : S → ℝ) (s t : ℝ) :
    poissonMatrix κ ν (s + t) =
      poissonMatrix κ ν s * poissonMatrix κ ν t := by
  letI : SeminormedRing (Matrix S S ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  let H : Matrix S S ℝ := convolutionMatrix (signedGenerator ν) - 1
  have hcomm : Commute ((s * κ) • H) ((t * κ) • H) :=
    ((Commute.refl H).smul_left (s * κ)).smul_right (t * κ)
  rw [poissonMatrix_exp, poissonMatrix_exp, poissonMatrix_exp]
  rw [add_mul, add_smul, NormedSpace.exp_add_of_commute hcomm]

theorem poissonMatrix_continuous (κ : ℝ) (ν : S → ℝ) :
    Continuous (poissonMatrix κ ν) := by
  letI : SeminormedRing (Matrix S S ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  have harg : Continuous (fun t : ℝ => (t * κ) •
      (convolutionMatrix (signedGenerator ν) - 1)) :=
    (continuous_id.mul continuous_const).smul continuous_const
  have hexp : Continuous (fun t : ℝ => NormedSpace.exp ℝ
      ((t * κ) • (convolutionMatrix (signedGenerator ν) - 1))) :=
    NormedSpace.exp_continuous.comp harg
  simpa only [← poissonMatrix_exp] using hexp

theorem poissonMatrix_identity_column (κ : ℝ) (ν : S → ℝ) (t : ℝ)
    (s : S) :
    poissonMatrix κ ν t s 1 = Real.exp (-(t * κ)) *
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
    have hp : A ^ n = convolutionMatrix (N ^ n) :=
      (map_pow (convolutionMatrix (S := S)) N n).symm
    simp [term, hp, convolutionMatrix_identity_column]
  change Real.exp (-c) * (∑' n, term n) s 1 = _
  rw [tsum_apply hsum, tsum_apply hsum_s]
  simp_rw [hterm]
  rfl

theorem poissonMatrix_identity_column_nonneg (κ : ℝ) (ν : S → ℝ)
    (hκ : 0 ≤ κ) (hνnonneg : ∀ s, 0 ≤ ν s)
    (hνsum : (∑ s : S, ν s) = 1)
    (t : ℝ) (ht : 0 ≤ t) (s : S) :
    0 ≤ poissonMatrix κ ν t s 1 := by
  rw [poissonMatrix_identity_column]
  apply mul_nonneg (Real.exp_nonneg _)
  apply tsum_nonneg
  intro n
  apply mul_nonneg
  · exact div_nonneg (pow_nonneg (mul_nonneg ht hκ) n) (Nat.cast_nonneg _)
  · exact (probability_power (signedGenerator ν)
      (signedGenerator_probability ν hνnonneg hνsum) n).1 s

theorem poissonMatrix_identity_column_sum (κ : ℝ) (ν : S → ℝ)
    (hνnonneg : ∀ s, 0 ≤ ν s)
    (hνsum : (∑ s : S, ν s) = 1) (t : ℝ) :
    (∑ s : S, poissonMatrix κ ν t s 1) = 1 := by
  letI : SeminormedRing (Matrix S S ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  let c : ℝ := t * κ
  let N : SignedLaw S := signedGenerator ν
  let A : Matrix S S ℝ := convolutionMatrix N
  let term : ℕ → Matrix S S ℝ :=
    fun n => (c ^ n / (n.factorial : ℝ)) • A ^ n
  have hsum : Summable term := by
    have hexp := NormedSpace.expSeries_summable' (𝕂 := ℝ) (c • A)
    convert hexp using 1
    funext n
    simp only [term, smul_pow, smul_smul, div_eq_mul_inv]
    congr 1
    ring
  have hsumCoeff (s : S) : Summable
      (fun n : ℕ => (c ^ n / (n.factorial : ℝ)) * (N ^ n) s) := by
    have hsum_s : Summable (fun n => term n s) :=
      (Pi.summable.mp hsum) s
    have hsum_ss : Summable (fun n => term n s 1) :=
      (Pi.summable.mp hsum_s) 1
    convert hsum_ss using 1
    funext n
    have hp : A ^ n = convolutionMatrix (N ^ n) :=
      (map_pow (convolutionMatrix (S := S)) N n).symm
    simp [term, hp, convolutionMatrix_identity_column]
  have hmass (n : ℕ) : (∑ s : S, (N ^ n) s) = 1 := by
    have hprob : IsProbabilityLaw (N ^ n) :=
      probability_power N (signedGenerator_probability ν hνnonneg hνsum) n
    simpa [totalMass, MonoidAlgebra.lift_apply, allOnes,
      Finsupp.sum_fintype] using hprob.2
  simp_rw [poissonMatrix_identity_column]
  rw [← Finset.mul_sum]
  rw [← Summable.tsum_finsetSum (s := Finset.univ)
    (fun s _ => hsumCoeff s)]
  simp_rw [← Finset.mul_sum, hmass, mul_one]
  rw [poisson_weights_tsum_eq_exp]
  rw [← Real.exp_add]
  simp [c]

noncomputable def poissonLaw (κ : ℝ) (ν : S → ℝ) (t : ℝ) :
    SignedLaw S := matrixFirstColumnLaw (poissonMatrix κ ν t)

theorem poissonLaw_coeff (κ : ℝ) (ν : S → ℝ) (t : ℝ) (s : S) :
    poissonLaw κ ν t s = Real.exp (-(t * κ)) *
      (∑' n : ℕ, (((t * κ) ^ n) / (n.factorial : ℝ)) *
        ((signedGenerator ν) ^ n) s) := by
  rw [poissonLaw, matrixFirstColumnLaw_coeff,
    poissonMatrix_identity_column]

theorem convolutionMatrix_poissonLaw (κ : ℝ) (ν : S → ℝ) (t : ℝ) :
    convolutionMatrix (poissonLaw κ ν t) = poissonMatrix κ ν t :=
  poissonMatrix_in_convolution_image κ ν t

theorem poissonLaw_zero (κ : ℝ) (ν : S → ℝ) :
    poissonLaw κ ν 0 = pointMass (1 : S) := by
  apply convolutionMatrix_injective
  rw [convolutionMatrix_poissonLaw, poissonMatrix_zero, pointMass_one,
    convolutionMatrix_one]

theorem poissonLaw_add (κ : ℝ) (ν : S → ℝ) (s t : ℝ) :
    poissonLaw κ ν (s + t) = poissonLaw κ ν s * poissonLaw κ ν t := by
  apply convolutionMatrix_injective
  rw [convolutionMatrix_poissonLaw, convolutionMatrix_mul,
    convolutionMatrix_poissonLaw, convolutionMatrix_poissonLaw,
    poissonMatrix_add]

theorem poissonLaw_continuousOn (κ : ℝ) (ν : S → ℝ) (s : S) :
    ContinuousOn (fun t => poissonLaw κ ν t s) (Set.Ici 0) := by
  have hentry : Continuous (fun M : Matrix S S ℝ => M s 1) :=
    (continuous_apply 1).comp (continuous_apply s)
  have hcont : Continuous (fun t : ℝ => poissonMatrix κ ν t s 1) :=
    hentry.comp (poissonMatrix_continuous κ ν)
  simpa only [poissonLaw, matrixFirstColumnLaw_coeff] using hcont.continuousOn

theorem poissonLaw_probability (κ : ℝ) (ν : S → ℝ)
    (hκ : 0 ≤ κ) (hνnonneg : ∀ s, 0 ≤ ν s)
    (hνsum : (∑ s : S, ν s) = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    IsProbabilityLaw (poissonLaw κ ν t) := by
  constructor
  · intro s
    rw [poissonLaw, matrixFirstColumnLaw_coeff]
    exact poissonMatrix_identity_column_nonneg κ ν hκ hνnonneg hνsum t ht s
  · have hsum := poissonMatrix_identity_column_sum κ ν hνnonneg hνsum t
    simpa [poissonLaw, matrixFirstColumnLaw_coeff, totalMass,
      MonoidAlgebra.lift_apply, allOnes, Finsupp.sum_fintype] using hsum

theorem compound_poisson_converse (κ : ℝ) (ν : S → ℝ)
    (hκ : 0 ≤ κ) (hνnonneg : ∀ s, 0 ≤ ν s)
    (hνsum : (∑ s : S, ν s) = 1) :
    ∃ μ : ℝ → SignedLaw S,
      (∀ s : S, ContinuousOn (fun t => μ t s) (Set.Ici 0)) ∧
      μ 0 = pointMass (1 : S) ∧
      (∀ t : ℝ, 0 ≤ t → IsProbabilityLaw (μ t)) ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → μ (s + t) = μ s * μ t) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ s : S,
        μ t s = Real.exp (-(t * κ)) *
          (∑' n : ℕ, (((t * κ) ^ n) / (n.factorial : ℝ)) *
            ((signedGenerator ν) ^ n) s)) := by
  refine ⟨poissonLaw κ ν, ?_, ?_, ?_, ?_, ?_⟩
  · exact poissonLaw_continuousOn κ ν
  · exact poissonLaw_zero κ ν
  · intro t ht
    exact poissonLaw_probability κ ν hκ hνnonneg hνsum t ht
  · intro s t _ _
    exact poissonLaw_add κ ν s t
  · intro t _ s
    exact poissonLaw_coeff κ ν t s

end MatrixConverse

end IndirectMultipliers
