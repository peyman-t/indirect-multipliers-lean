import IndirectMultipliers.CountVariance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Score derivatives for the saturated Poisson channel. -/

namespace IndirectMultipliers.CountInformation

open scoped NNReal
open ProbabilityTheory

noncomputable def pmf (θ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-θ) * θ ^ n / (n.factorial : ℝ)

noncomputable def score (θ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) / θ - 1

private theorem exp_neg_hasDerivAt (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-θ)) θ := by
  convert (Real.hasDerivAt_exp (-θ)).comp θ ((hasDerivAt_id θ).neg) using 1
  ring

theorem pmf_hasDerivAt (θ : ℝ) (n : ℕ) :
    HasDerivAt (fun t : ℝ => pmf t n)
      ((-Real.exp (-θ) * θ ^ n +
        Real.exp (-θ) * ((n : ℝ) * θ ^ (n - 1))) /
          (n.factorial : ℝ)) θ := by
  have h := (exp_neg_hasDerivAt θ).mul (hasDerivAt_pow n θ)
  have hdiv := h.div_const (n.factorial : ℝ)
  convert hdiv using 1

theorem pmf_zero_hasDerivAt (θ : ℝ) :
    HasDerivAt (fun t : ℝ => pmf t 0) (-pmf θ 0) θ := by
  simpa [pmf] using pmf_hasDerivAt θ 0

theorem pmf_succ_hasDerivAt (θ : ℝ) (n : ℕ) :
    HasDerivAt (fun t : ℝ => pmf t (n + 1))
      (pmf θ n - pmf θ (n + 1)) θ := by
  have h := pmf_hasDerivAt θ (n + 1)
  convert h using 1
  unfold pmf
  rw [Nat.factorial_succ]
  push_cast
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
  ring

theorem pmf_score_hasDerivAt (θ : ℝ) (hθ : 0 < θ) (n : ℕ) :
    HasDerivAt (fun t : ℝ => pmf t n)
      (pmf θ n * ((n : ℝ) / θ - 1)) θ := by
  have h := pmf_hasDerivAt θ n
  convert h using 1
  unfold pmf
  cases n with
  | zero => simp
  | succ n =>
      have hθ0 : θ ≠ 0 := ne_of_gt hθ
      simp only [Nat.succ_sub_one]
      push_cast
      field_simp
      ring

noncomputable def tailProb (θ : ℝ) (L : ℕ) : ℝ :=
  1 - ∑ j ∈ Finset.range L, pmf θ j

private theorem tailProb_succ (θ : ℝ) (L : ℕ) :
    tailProb θ (L + 1) = tailProb θ L - pmf θ L := by
  simp [tailProb, Finset.sum_range_succ]
  ring

/-- The derivative of the probability of the saturated symbol is the mass
at the preceding unsaturated count. -/
theorem tailProb_hasDerivAt (θ : ℝ) : ∀ L : ℕ,
    HasDerivAt (fun t : ℝ => tailProb t (L + 1)) (pmf θ L) θ
  | 0 => by
      have h := (hasDerivAt_const θ (1 : ℝ)).sub (pmf_zero_hasDerivAt θ)
      convert h using 1 <;> simp [tailProb]
  | L + 1 => by
      have h := (tailProb_hasDerivAt θ L).sub (pmf_succ_hasDerivAt θ L)
      convert h using 1
      · funext t
        rw [show L + 1 + 1 = (L + 1) + 1 by omega,
          tailProb_succ]
      · ring

theorem pmf_pos (θ : ℝ) (hθ : 0 < θ) (n : ℕ) : 0 < pmf θ n := by
  unfold pmf
  exact div_pos (mul_pos (Real.exp_pos _) (pow_pos hθ _))
    (by exact_mod_cast Nat.factorial_pos n)

theorem pmf_eq_poisson (θ : ℝ) (hθ : 0 ≤ θ) (n : ℕ) :
    pmf θ n = poissonPMFReal ⟨θ, hθ⟩ n := rfl

theorem tailProb_eq_tsum (θ : ℝ) (hθ : 0 ≤ θ) (L : ℕ) :
    tailProb θ L = ∑' n : ℕ, pmf θ (n + L) := by
  let r : ℝ≥0 := ⟨θ, hθ⟩
  have hsum := (poissonPMFRealSum r).summable.sum_add_tsum_nat_add L
  have hnorm := (poissonPMFRealSum r).tsum_eq
  rw [hnorm] at hsum
  unfold tailProb
  simp_rw [pmf_eq_poisson θ hθ]
  linarith

theorem tailProb_pos (θ : ℝ) (hθ : 0 < θ) (L : ℕ) :
    0 < tailProb θ L := by
  have hshift : Summable (fun n : ℕ => pmf θ (n + L)) := by
    have h : Summable (fun n : ℕ => pmf θ n) := by
      simpa only [pmf_eq_poisson θ hθ.le] using
        (poissonPMFRealSum (⟨θ, hθ.le⟩ : ℝ≥0)).summable
    exact (summable_nat_add_iff L).mpr h
  have hsplit := hshift.tsum_eq_zero_add
  have hrest : 0 ≤ (∑' n : ℕ, pmf θ (n + 1 + L)) := by
    apply tsum_nonneg
    intro n
    exact (pmf_pos θ hθ _).le
  rw [tailProb_eq_tsum θ hθ.le L]
  simp only [Nat.zero_add] at hsplit
  linarith [pmf_pos θ hθ L]

private theorem pmf_score_succ (θ : ℝ) (hθ : 0 < θ) (n : ℕ) :
    pmf θ (n + 1) * (((n + 1 : ℕ) : ℝ) / θ - 1) =
      pmf θ n - pmf θ (n + 1) := by
  exact (pmf_score_hasDerivAt θ hθ (n + 1)).unique
    (pmf_succ_hasDerivAt θ n)

theorem tail_score_sum (θ : ℝ) (hθ : 0 < θ) (L : ℕ) (hL : 0 < L) :
    (∑' n : ℕ, pmf θ (n + L) * (((n + L : ℕ) : ℝ) / θ - 1)) =
      pmf θ (L - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  let f : ℕ → ℝ := fun n => pmf θ (n + k)
  have hf : Summable f := by
    have hp : Summable (fun n : ℕ => pmf θ n) := by
      simpa only [pmf_eq_poisson θ hθ.le] using
        (poissonPMFRealSum (⟨θ, hθ.le⟩ : ℝ≥0)).summable
    exact (summable_nat_add_iff k).mpr hp
  have hsplit := hf.tsum_eq_zero_add
  have hterm (n : ℕ) :
      pmf θ (n + (k + 1)) * (((n + (k + 1) : ℕ) : ℝ) / θ - 1) =
        f n - f (n + 1) := by
    have h := pmf_score_succ θ hθ (n + k)
    convert h using 1; simp [f, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  simp_rw [hterm]
  rw [Summable.tsum_sub hf ((summable_nat_add_iff 1).mpr hf)]
  have hf0 : f 0 = pmf θ k := by simp [f]
  rw [hf0] at hsplit
  simp only [Nat.succ_sub_one]
  linarith

private theorem score_first_summable (θ : ℝ) (hθ : 0 < θ) :
    Summable (fun n : ℕ => pmf θ n * score θ n) := by
  let r : ℝ≥0 := ⟨θ, hθ.le⟩
  have hp : Summable (fun n : ℕ => pmf θ n) := by
    simpa only [pmf_eq_poisson θ hθ.le] using (poissonPMFRealSum r).summable
  have hm : Summable (fun n : ℕ => (n : ℝ) * pmf θ n) := by
    simpa only [pmf_eq_poisson θ hθ.le] using
      CountMoments.poisson_mean_summable r
  have hfun : (fun n : ℕ => pmf θ n * score θ n) =
      (fun n : ℕ => (1 / θ) * ((n : ℝ) * pmf θ n) - pmf θ n) := by
    funext n
    dsimp [score]
    ring
  rw [hfun]
  exact (hm.mul_left (1 / θ)).sub hp

private theorem score_second_summable (θ : ℝ) (hθ : 0 < θ) :
    Summable (fun n : ℕ => pmf θ n * score θ n ^ 2) := by
  let r : ℝ≥0 := ⟨θ, hθ.le⟩
  have hp : Summable (fun n : ℕ => pmf θ n) := by
    simpa only [pmf_eq_poisson θ hθ.le] using (poissonPMFRealSum r).summable
  have hm : Summable (fun n : ℕ => (n : ℝ) * pmf θ n) := by
    simpa only [pmf_eq_poisson θ hθ.le] using
      CountMoments.poisson_mean_summable r
  have hm2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * pmf θ n) := by
    simpa only [pmf_eq_poisson θ hθ.le] using
      CountVariance.raw_second_summable r
  have hfun : (fun n : ℕ => pmf θ n * score θ n ^ 2) =
      (fun n : ℕ => (1 / θ ^ 2) * ((n : ℝ) ^ 2 * pmf θ n) -
        (2 / θ) * ((n : ℝ) * pmf θ n) + pmf θ n) := by
    funext n
    dsimp [score]
    have hθ0 : θ ≠ 0 := ne_of_gt hθ
    field_simp
    ring
  rw [hfun]
  exact ((hm2.mul_left (1 / θ ^ 2)).sub (hm.mul_left (2 / θ))).add hp

theorem poisson_score_second_moment (θ : ℝ) (hθ : 0 < θ) :
    (∑' n : ℕ, pmf θ n * score θ n ^ 2) = 1 / θ := by
  let r : ℝ≥0 := ⟨θ, hθ.le⟩
  have hp : Summable (fun n : ℕ => pmf θ n) := by
    simpa only [pmf_eq_poisson θ hθ.le] using (poissonPMFRealSum r).summable
  have hm : Summable (fun n : ℕ => (n : ℝ) * pmf θ n) := by
    simpa only [pmf_eq_poisson θ hθ.le] using
      CountMoments.poisson_mean_summable r
  have hm2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * pmf θ n) := by
    simpa only [pmf_eq_poisson θ hθ.le] using
      CountVariance.raw_second_summable r
  have hfun : (fun n : ℕ => pmf θ n * score θ n ^ 2) =
      (fun n : ℕ => (1 / θ ^ 2) * ((n : ℝ) ^ 2 * pmf θ n) -
        (2 / θ) * ((n : ℝ) * pmf θ n) + pmf θ n) := by
    funext n
    dsimp [score]
    have hθ0 : θ ≠ 0 := ne_of_gt hθ
    field_simp
    ring
  rw [hfun, Summable.tsum_add ((hm2.mul_left (1 / θ ^ 2)).sub
    (hm.mul_left (2 / θ))) hp, Summable.tsum_sub
      (hm2.mul_left (1 / θ ^ 2)) (hm.mul_left (2 / θ)),
    tsum_mul_left, tsum_mul_left]
  have hmass : (∑' n : ℕ, pmf θ n) = 1 := by
    simpa only [pmf_eq_poisson θ hθ.le] using (poissonPMFRealSum r).tsum_eq
  have hmean : (∑' n : ℕ, (n : ℝ) * pmf θ n) = θ := by
    simpa only [pmf_eq_poisson θ hθ.le] using CountMoments.poisson_mean r
  have hsecond : (∑' n : ℕ, (n : ℝ) ^ 2 * pmf θ n) = θ ^ 2 + θ := by
    simpa only [pmf_eq_poisson θ hθ.le] using
      CountMoments.poisson_second_raw_moment r
  rw [hmass, hmean, hsecond]
  have hθ0 : θ ≠ 0 := ne_of_gt hθ
  field_simp
  ring

private theorem weighted_score_cauchy (p X : ℕ → ℝ) (t : ℝ)
    (hp0 : ∀ n, 0 ≤ p n)
    (hp : Summable p) (hpsum : (∑' n, p n) = t) (ht : 0 < t)
    (h1 : Summable (fun n => X n * p n))
    (h2 : Summable (fun n => X n ^ 2 * p n)) :
    (∑' n, X n * p n) ^ 2 / t ≤
      (∑' n, X n ^ 2 * p n) := by
  let m : ℝ := ∑' n, X n * p n
  let a : ℝ := m / t
  have hfun : (fun n : ℕ => (X n - a) ^ 2 * p n) =
      (fun n : ℕ => X n ^ 2 * p n - (2 * a) * (X n * p n) +
        a ^ 2 * p n) := by
    funext n
    ring
  have hsum : (∑' n, (X n - a) ^ 2 * p n) =
      (∑' n, X n ^ 2 * p n) - 2 * a * m + a ^ 2 * t := by
    rw [hfun, Summable.tsum_add (h2.sub (h1.mul_left (2 * a)))
      (hp.mul_left (a ^ 2)), Summable.tsum_sub h2 (h1.mul_left (2 * a)),
      tsum_mul_left, tsum_mul_left, hpsum]
  have hnonneg : 0 ≤ (∑' n, (X n - a) ^ 2 * p n) := by
    apply tsum_nonneg
    intro n
    exact mul_nonneg (sq_nonneg _) (hp0 n)
  rw [hsum] at hnonneg
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hcenter :
      (∑' n, X n ^ 2 * p n) - 2 * a * m + a ^ 2 * t =
        (∑' n, X n ^ 2 * p n) - m ^ 2 / t := by
    dsimp [a]
    field_simp
    ring
  rw [hcenter] at hnonneg
  change m ^ 2 / t ≤ (∑' n, X n ^ 2 * p n)
  linarith

private theorem tail_score_square_bound (θ : ℝ) (hθ : 0 < θ)
    (L : ℕ) (hL : 0 < L) :
    pmf θ (L - 1) ^ 2 / tailProb θ L ≤
      (∑' n : ℕ, pmf θ (n + L) * score θ (n + L) ^ 2) := by
  let p : ℕ → ℝ := fun n => pmf θ (n + L)
  let X : ℕ → ℝ := fun n => score θ (n + L)
  have hpfull : Summable (fun n : ℕ => pmf θ n) := by
    simpa only [pmf_eq_poisson θ hθ.le] using
      (poissonPMFRealSum (⟨θ, hθ.le⟩ : ℝ≥0)).summable
  have hp : Summable p := (summable_nat_add_iff L).mpr hpfull
  have hfirst : Summable (fun n => X n * p n) := by
    simpa [X, p, mul_comm] using
      (summable_nat_add_iff L).mpr (score_first_summable θ hθ)
  have hsecond : Summable (fun n => X n ^ 2 * p n) := by
    simpa [X, p, mul_comm] using
      (summable_nat_add_iff L).mpr (score_second_summable θ hθ)
  have hmass : (∑' n, p n) = tailProb θ L :=
    (tailProb_eq_tsum θ hθ.le L).symm
  have hscore : (∑' n, X n * p n) = pmf θ (L - 1) := by
    have hsym : (fun n : ℕ => X n * p n) =
        (fun n => pmf θ (n + L) * score θ (n + L)) := by
      funext n
      dsimp [X, p]
      ring
    rw [hsym]
    simpa only [score] using tail_score_sum θ hθ L hL
  have h := weighted_score_cauchy p X (tailProb θ L)
    (fun n => (pmf_pos θ hθ (n + L)).le) hp hmass
    (tailProb_pos θ hθ L) hfirst hsecond
  rw [hscore] at h
  simpa [X, p, mul_comm] using h

theorem pmf_deriv (θ : ℝ) (hθ : 0 < θ) (n : ℕ) :
    deriv (fun t : ℝ => pmf t n) θ =
      pmf θ n * ((n : ℝ) / θ - 1) :=
  (pmf_score_hasDerivAt θ hθ n).deriv

theorem tailProb_deriv (θ : ℝ) (L : ℕ) (hL : 0 < L) :
    deriv (fun t : ℝ => tailProb t L) θ = pmf θ (L - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  simpa using (tailProb_hasDerivAt θ k).deriv

/-- Categorical Fisher information computed from the derivatives of the
`L` unsaturated masses and the saturated tail mass. -/
noncomputable def categoricalFI (β θ : ℝ) (L : ℕ) : ℝ :=
  β ^ 2 *
    ((∑ j ∈ Finset.range L,
      (deriv (fun t : ℝ => pmf t j) θ) ^ 2 / pmf θ j) +
      (deriv (fun t : ℝ => tailProb t L) θ) ^ 2 /
        tailProb θ L)

theorem categoricalFI_formula (β θ : ℝ) (hθ : 0 < θ)
    (L : ℕ) (hL : 0 < L) :
    categoricalFI β θ L =
      β ^ 2 *
        ((∑ j ∈ Finset.range L,
          pmf θ j * ((j : ℝ) / θ - 1) ^ 2) +
          pmf θ (L - 1) ^ 2 / tailProb θ L) := by
  unfold categoricalFI
  congr 1
  rw [tailProb_deriv θ L hL]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [pmf_deriv θ hθ j]
  have hp : pmf θ j ≠ 0 := ne_of_gt (pmf_pos θ hθ j)
  field_simp
  ring

/-- Saturation cannot increase Fisher information relative to the uncensored
Poisson count. -/
theorem categoricalFI_le_uncensored (β θ : ℝ) (hθ : 0 < θ)
    (L : ℕ) (hL : 0 < L) :
    categoricalFI β θ L ≤ β ^ 2 / θ := by
  have hsplit := (score_second_summable θ hθ).sum_add_tsum_nat_add L
  have hfull := poisson_score_second_moment θ hθ
  rw [hfull] at hsplit
  have htail := tail_score_square_bound θ hθ L hL
  have hinner :
      (∑ j ∈ Finset.range L, pmf θ j * score θ j ^ 2) +
        pmf θ (L - 1) ^ 2 / tailProb θ L ≤ 1 / θ := by
    linarith [hsplit, htail]
  rw [categoricalFI_formula β θ hθ L hL]
  change β ^ 2 *
      ((∑ j ∈ Finset.range L, pmf θ j * score θ j ^ 2) +
        pmf θ (L - 1) ^ 2 / tailProb θ L) ≤ β ^ 2 / θ
  calc
    β ^ 2 *
        ((∑ j ∈ Finset.range L, pmf θ j * score θ j ^ 2) +
          pmf θ (L - 1) ^ 2 / tailProb θ L) ≤
        β ^ 2 * (1 / θ) :=
      mul_le_mul_of_nonneg_left hinner (sq_nonneg β)
    _ = β ^ 2 / θ := by ring

theorem categoricalFI_le_price (β q : ℝ) (hβ : 0 < β) (hq : 0 < q)
    (L : ℕ) (hL : 0 < L) :
    categoricalFI β (β * q) L ≤ β / q := by
  have h := categoricalFI_le_uncensored β (β * q) (mul_pos hβ hq) L hL
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have hq0 : q ≠ 0 := ne_of_gt hq
  have heq : β ^ 2 / (β * q) = β / q := by
    field_simp
    ring
  rw [heq] at h
  exact h

/-- The derivatives appearing in `categoricalFI` are exactly the derivatives
with respect to price `q`, after the change of variable `θ=βq`. -/
theorem pmf_price_hasDerivAt (β q : ℝ) (hβ : 0 < β) (hq : 0 < q)
    (n : ℕ) :
    HasDerivAt (fun x : ℝ => pmf (β * x) n)
      (β * pmf (β * q) n * score (β * q) n) q := by
  have hlin : HasDerivAt (fun x : ℝ => β * x) β q := by
    simpa using (hasDerivAt_id q).const_mul β
  have h := (pmf_score_hasDerivAt (β * q) (mul_pos hβ hq) n).comp q hlin
  convert h using 1; simp only [score]
  ring

theorem tail_price_hasDerivAt (β q : ℝ) (L : ℕ) (hL : 0 < L) :
    HasDerivAt (fun x : ℝ => tailProb (β * x) L)
      (β * pmf (β * q) (L - 1)) q := by
  have hlin : HasDerivAt (fun x : ℝ => β * x) β q := by
    simpa using (hasDerivAt_id q).const_mul β
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  have h := (tailProb_hasDerivAt (β * q) k).comp q hlin
  convert h using 1; simp
  ring

noncomputable def priceFI (β q : ℝ) (L : ℕ) : ℝ :=
  (∑ j ∈ Finset.range L,
    (deriv (fun x : ℝ => pmf (β * x) j) q) ^ 2 / pmf (β * q) j) +
    (deriv (fun x : ℝ => tailProb (β * x) L) q) ^ 2 /
      tailProb (β * q) L

theorem priceFI_eq_categoricalFI (β q : ℝ) (hβ : 0 < β)
    (hq : 0 < q) (L : ℕ) (hL : 0 < L) :
    priceFI β q L = categoricalFI β (β * q) L := by
  have hθ : 0 < β * q := mul_pos hβ hq
  have hterm (j : ℕ) :
      (deriv (fun x : ℝ => pmf (β * x) j) q) ^ 2 / pmf (β * q) j =
        β ^ 2 * ((deriv (fun t : ℝ => pmf t j) (β * q)) ^ 2 /
          pmf (β * q) j) := by
    rw [(pmf_price_hasDerivAt β q hβ hq j).deriv,
      (pmf_score_hasDerivAt (β * q) hθ j).deriv]
    dsimp [score]
    ring
  have htail :
      (deriv (fun x : ℝ => tailProb (β * x) L) q) ^ 2 /
          tailProb (β * q) L =
        β ^ 2 * ((deriv (fun t : ℝ => tailProb t L) (β * q)) ^ 2 /
          tailProb (β * q) L) := by
    rw [(tail_price_hasDerivAt β q L hL).deriv,
      (tailProb_deriv (β * q) L hL)]
    ring
  unfold priceFI categoricalFI
  rw [Finset.sum_congr rfl (fun j _ => hterm j), htail, ← Finset.mul_sum]
  ring

theorem priceFI_formula (β q : ℝ) (hβ : 0 < β) (hq : 0 < q)
    (L : ℕ) (hL : 0 < L) :
    priceFI β q L =
      β ^ 2 *
        ((∑ j ∈ Finset.range L,
          pmf (β * q) j * ((j : ℝ) / (β * q) - 1) ^ 2) +
          pmf (β * q) (L - 1) ^ 2 / tailProb (β * q) L) := by
  rw [priceFI_eq_categoricalFI β q hβ hq L hL,
    categoricalFI_formula β (β * q) (mul_pos hβ hq) L hL]

theorem priceFI_le_poisson (β q : ℝ) (hβ : 0 < β) (hq : 0 < q)
    (L : ℕ) (hL : 0 < L) :
    priceFI β q L ≤ β / q := by
  rw [priceFI_eq_categoricalFI β q hβ hq L hL]
  exact categoricalFI_le_price β q hβ hq L hL

end IndirectMultipliers.CountInformation
