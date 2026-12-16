import IndirectMultipliers.AdaptiveBinary
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace IndirectMultipliers.AdaptiveBinary

open Real

/-! A direct calculus proof of the single-probe data-processing bound.
Write t = β q and u = δ / q.  The KL of a thresholded exponential
observation never exceeds the unthresholded KL u − log (1 + u). -/

private theorem nonneg_from_deriv {f : ℝ → ℝ} (h0 : f 0 = 0)
    (hf : ∀ x : ℝ, 0 ≤ x → ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro y hy
      obtain ⟨_, hd, _⟩ := hf y hy
      exact hd.continuousAt.continuousWithinAt
    · intro y hy
      obtain ⟨_, hd, _⟩ := hf y (interior_subset hy)
      exact hd.differentiableAt.differentiableWithinAt
    · intro y hy
      obtain ⟨_, hd, hd0⟩ := hf y (interior_subset hy)
      rw [hd.deriv]
      exact hd0
  exact h0 ▸ hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx

private theorem survival_ineq (y : ℝ) (hy : 0 ≤ y) :
    (1 + y / 2) * (1 - exp (-y)) ≤ y := by
  let f := fun x : ℝ => x - (1 + x / 2) * (1 - exp (-x))
  apply sub_nonneg.mp
  refine nonneg_from_deriv (f := f) (by simp [f]) ?_ hy
  intro x hx
  have dh := hasDerivAt_id' x
  refine ⟨_, dh.sub (((dh.div_const 2).const_add 1).mul
    ((dh.neg.exp).const_sub 1)), ?_⟩
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp x) (exp_pos (-x)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h
  linarith

private theorem exp_sq_bound (t : ℝ) (ht : 0 ≤ t) : t ^ 2 ≤ exp t - 1 := by
  have h := Real.sum_le_exp_of_nonneg ht 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith [mul_nonneg ht (sq_nonneg (t - 3 / 2))]

private theorem exp_rel_bound (u : ℝ) (hu : 0 ≤ u) :
    u - log (1 + u) ≤ u ^ 2 / 2 := by
  let f := fun x : ℝ => x ^ 2 / 2 - (x - log (1 + x))
  apply sub_nonneg.mp
  refine nonneg_from_deriv (f := f) (by simp [f]) ?_ hu
  intro x hx
  have dh := hasDerivAt_id' x
  have hx1 : 0 < 1 + x := by linarith
  refine ⟨_, ((dh.pow 2).div_const 2).sub
    (dh.sub ((dh.const_add 1).log hx1.ne')), ?_⟩
  field_simp
  exact div_nonneg (by nlinarith [sq_nonneg x]) hx1.le

private theorem normalized_slope (t u : ℝ) (ht : 0 < t) (hu : 0 ≤ u) :
    t * (1 + u) * (1 - exp (-(t * u))) ≤ u * (exp t - exp (-(t * u))) := by
  let h := 1 - exp (-(t * u))
  let E := exp t - 1
  have h0 : 0 ≤ h := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg ht.le hu)))
  have hsq : t ^ 2 ≤ E := exp_sq_bound t ht.le
  have hE := (sq_nonneg t).trans hsq
  have hlin : t ≤ 1 + E / 2 := by
    calc
      t ≤ 1 / 2 + t ^ 2 / 2 := by linarith only [sq_nonneg (t - 1)]
      _ ≤ 1 + E / 2 := add_le_add (by norm_num) (div_le_div_of_nonneg_right hsq (by norm_num))
  have hmul : t ^ 2 + t * (t * u) ≤ E + (1 + E / 2) * (t * u) :=
    add_le_add hsq (mul_le_mul_of_nonneg_right hlin (mul_nonneg ht.le hu))
  have haux : (1 + t * u / 2) * h * E ≤ t * u * E :=
    mul_le_mul_of_nonneg_right (survival_ineq (t * u) (mul_nonneg ht.le hu)) hE
  apply le_of_mul_le_mul_left _ ht
  calc
    t * (t * (1 + u) * (1 - exp (-(t * u)))) =
        (t ^ 2 + t * (t * u)) * h := by dsimp [h]; ring
    _ ≤ (E + (1 + E / 2) * (t * u)) * h := mul_le_mul_of_nonneg_right hmul h0
    _ ≤ t * (u * (exp t - exp (-(t * u)))) := by
          dsimp [E, h] at *
          linarith

private theorem normalized_KL (t u : ℝ) (ht : 0 < t) (hu : 0 ≤ u) :
    (1 - exp (-t)) * (log (1 - exp (-t)) - log (1 - exp (-(t * (1 + u))))) +
      exp (-t) * (t * u) ≤ u - log (1 + u) := by
  let f := fun x : ℝ => (x - log (1 + x)) -
    ((1 - exp (-t)) * (log (1 - exp (-t)) - log (1 - exp (-(t * (1 + x))))) +
      exp (-t) * (t * x))
  apply sub_nonneg.mp
  refine nonneg_from_deriv (f := f) (by simp [f]) ?_ hu
  intro x hx
  have dh := hasDerivAt_id' x
  have hx1 : 0 < 1 + x := by linarith
  have hr : 0 < 1 - exp (-(t * (1 + x))) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ht hx1)))
  have dr := (((dh.const_add 1).const_mul t).neg.exp).const_sub 1
  have dkl := (((dr.log hr.ne').const_sub (log (1 - exp (-t)))).const_mul
    (1 - exp (-t))).add ((dh.const_mul t).const_mul (exp (-t)))
  refine ⟨_, (dh.sub ((dh.const_add 1).log hx1.ne')).sub dkl, ?_⟩
  have h := mul_le_mul_of_nonneg_left (normalized_slope t x ht hx) (exp_pos (-t)).le
  have h1 : exp (-t) * exp t = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have h2 : exp (-(t * (1 + x))) = exp (-t) * exp (-(t * x)) := by
    rw [← exp_add]; congr 1; ring
  have h3 : t * (1 + x) * (exp (-t) - exp (-(t * (1 + x)))) ≤
      x * (1 - exp (-(t * (1 + x)))) := by
    rw [h2]
    linarith [congrArg (fun z => x * z) h1]
  field_simp
  exact div_nonneg (by linarith only [h3]) (mul_nonneg hx1.le hr.le)

/-- An exponential mark is a thresholded exponential waiting time.
Its one-probe relative entropy is at most the waiting-time relative entropy,
for every positive separation, including separations larger than q. -/
theorem KL_mark_le_exponential (β q δ : ℝ)
    (hβ : 0 < β) (hq : 0 < q) (hδ : 0 < δ) :
    bernoulliKL (markProb β q) (markProb β (q + δ)) ≤
      δ / q - log (1 + δ / q) := by
  have ht := mul_pos hβ hq
  have hu := div_pos hδ hq
  have h := normalized_KL (β * q) (δ / q) ht hu.le
  have h1 : -(β * q * (1 + δ / q)) = -β * (q + δ) := by field_simp; ring
  have h2 : -(β * q) = -β * q := by ring
  have h3 : β * q * (δ / q) = -β * q - -β * (q + δ) := by field_simp; ring
  rw [h1, h2, h3] at h
  have hp := markProb_pos β q hβ hq
  have hr := markProb_pos β (q + δ) hβ (by linarith)
  unfold bernoulliKL
  rw [Real.log_div hp.ne' hr.ne']
  unfold markProb
  rw [sub_sub_cancel, sub_sub_cancel, Real.log_div (exp_pos _).ne' (exp_pos _).ne',
    Real.log_exp, Real.log_exp]
  exact h

theorem KL_mark_quadratic (β q δ : ℝ)
    (hβ : 0 < β) (hq : 0 < q) (hδ : 0 < δ) :
    bernoulliKL (markProb β q) (markProb β (q + δ)) ≤
      (δ / q) ^ 2 / 2 :=
  (KL_mark_le_exponential β q δ hβ hq hδ).trans (exp_rel_bound _ (div_pos hδ hq).le)

/-- Exact path chain rule with the full exponential information as an upper bound. -/
theorem adaptive_tree_KL_exponential :
    {n : ℕ} → (tree : PositivePolicyTree n) → (q δ : ℝ) →
      0 < q → 0 < δ →
      pathKL (pairedWeights tree q δ) ≤
        (n : ℝ) * (δ / q - log (1 + δ / q))
  | _, .leaf, _, _, _, _ => by
      change 1 * log (1 / 1) + 0 ≤ _
      simp
  | _, .node (n := n) β hβ zero one, q, δ, hq, hδ => by
      rw [pathKL_node β hβ zero one q δ hq hδ]
      have hz := mul_le_mul_of_nonneg_left
        (adaptive_tree_KL_exponential zero q δ hq hδ) (sub_nonneg.mpr (markProb_lt_one β q).le)
      have ho := mul_le_mul_of_nonneg_left
        (adaptive_tree_KL_exponential one q δ hq hδ) (markProb_pos β q hβ hq).le
      exact (add_le_add (add_le_add (KL_mark_le_exponential β q δ hβ hq hδ) hz) ho).trans
        (by push_cast; apply le_of_eq; ring)

/-- The sharp decision threshold log(3)/2 and the one-probe upper bound
give the improved fixed-budget converse. -/
theorem sample_count_from_exponential {n : ℕ} {q δ : ℝ}
    (hq : 0 < q) (hδ : 0 < δ)
    (h : log 3 / 2 ≤ (n : ℝ) * (δ / q - log (1 + δ / q))) :
    log 3 * (q / δ) ^ 2 ≤ (n : ℝ) := by
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (exp_rel_bound _ (div_pos hδ hq).le) (Nat.cast_nonneg n))
  field_simp at h' ⊢
  rw [le_div_iff₀ (by positivity)] at h'
  rw [div_le_iff₀ (by positivity)]
  linarith

end IndirectMultipliers.AdaptiveBinary
