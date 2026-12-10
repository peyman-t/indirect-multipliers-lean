import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import IndirectMultipliers.Bounds

namespace IndirectMultipliers.AdaptiveBinary

/-- KL divergence between two Bernoulli laws, with natural logarithms. -/
noncomputable def bernoulliKL (p r : ℝ) : ℝ :=
  p * Real.log (p / r) + (1 - p) * Real.log ((1 - p) / (1 - r))

/-- Pearson's chi-square divergence of the same Bernoulli laws. -/
noncomputable def bernoulliChiSq (p r : ℝ) : ℝ :=
  (p - r) ^ 2 / (r * (1 - r))

/-- The exact Bernoulli `KL ≤ χ²` step used in the adaptive-scale bound. -/
theorem bernoulliKL_le_chiSq (p r : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hr1 : r < 1) :
    bernoulliKL p r ≤ bernoulliChiSq p r := by
  have hleft : p * Real.log (p / r) ≤ p * (p / r - 1) :=
    mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hp hr)) (le_of_lt hp)
  have hright : (1 - p) * Real.log ((1 - p) / (1 - r)) ≤
      (1 - p) * ((1 - p) / (1 - r) - 1) :=
    mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith)))
      (by linarith)
  calc
    bernoulliKL p r ≤
        p * (p / r - 1) + (1 - p) * ((1 - p) / (1 - r) - 1) := by
      exact add_le_add hleft hright
    _ = bernoulliChiSq p r := by
      unfold bernoulliChiSq
      have hr0 : r ≠ 0 := ne_of_gt hr
      have hr10 : 1 - r ≠ 0 := by linarith
      field_simp
      ring

/-- OR mark probability at price `q` and scale `β`. -/
noncomputable def markProb (β q : ℝ) : ℝ := 1 - Real.exp (-β * q)

theorem markProb_pos (β q : ℝ) (hβ : 0 < β) (hq : 0 < q) :
    0 < markProb β q := by
  unfold markProb
  have harg : -β * q < 0 := by nlinarith [mul_pos hβ hq]
  have he : Real.exp (-β * q) < 1 := Real.exp_lt_one_iff.mpr harg
  linarith

theorem markProb_lt_one (β q : ℝ) : markProb β q < 1 := by
  unfold markProb
  have he := Real.exp_pos (-β * q)
  linarith

/-- χ² factorization for no-mark probabilities `u` and `u*v`. -/
theorem chiSq_survival_factor (u v : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : 1 - u * v ≠ 0) :
    bernoulliChiSq (1 - u) (1 - u * v) =
      (u / v) * (1 - v) ^ 2 / (1 - u * v) := by
  unfold bernoulliChiSq
  field_simp
  ring

/-- The exact one-probe χ² expression in the paper. -/
theorem chiSq_mark_formula (β q δ : ℝ)
    (hβ : 0 < β) (hq : 0 < q) (hδ : 0 < δ) :
    bernoulliChiSq (markProb β q) (markProb β (q + δ)) =
      Real.exp (-β * (q - δ)) * (1 - Real.exp (-β * δ)) ^ 2 /
        (1 - Real.exp (-β * (q + δ))) := by
  have hsum : Real.exp (-β * (q + δ)) =
      Real.exp (-β * q) * Real.exp (-β * δ) := by
    rw [show -β * (q + δ) = -β * q + -β * δ by ring, Real.exp_add]
  have hdiff : Real.exp (-β * (q - δ)) =
      Real.exp (-β * q) / Real.exp (-β * δ) := by
    rw [show -β * (q - δ) = -β * q - (-β * δ) by ring, Real.exp_sub]
  have hden : 1 - Real.exp (-β * q) * Real.exp (-β * δ) ≠ 0 := by
    rw [← hsum]
    have harg : -β * (q + δ) < 0 := by nlinarith [mul_pos hβ (add_pos hq hδ)]
    have he : Real.exp (-β * (q + δ)) < 1 := Real.exp_lt_one_iff.mpr harg
    linarith
  unfold markProb
  rw [hsum, hdiff]
  exact chiSq_survival_factor _ _ (Real.exp_ne_zero _) (Real.exp_ne_zero _) hden

/-- Algebraic relation between the zero probability and hyperbolic sine. -/
theorem exp_survival_sinh (t : ℝ) (ht : 0 < t) :
    Real.exp (-t / 2) / (1 - Real.exp (-t)) =
      1 / (2 * Real.sinh (t / 2)) := by
  have hprod : 1 - Real.exp (-t) =
      Real.exp (-t / 2) * (2 * Real.sinh (t / 2)) := by
    have hsum : Real.exp (-t) = Real.exp (-t / 2) * Real.exp (-t / 2) := by
      calc
        Real.exp (-t) = Real.exp (-t / 2 + -t / 2) := by congr 1; ring
        _ = Real.exp (-t / 2) * Real.exp (-t / 2) := Real.exp_add _ _
    have hcancel : Real.exp (-t / 2) * Real.exp (t / 2) = 1 := by
      rw [show -t / 2 = -(t / 2) by ring, Real.exp_neg]
      exact inv_mul_cancel₀ (Real.exp_ne_zero _)
    calc
      1 - Real.exp (-t) =
          1 - Real.exp (-t / 2) * Real.exp (-t / 2) := by rw [hsum]
      _ = Real.exp (-t / 2) *
          (Real.exp (t / 2) - Real.exp (-t / 2)) := by
            rw [← hcancel]
            ring
      _ = Real.exp (-t / 2) * (2 * Real.sinh (t / 2)) := by
            rw [Real.sinh_eq]
            ring
  have hv0 : Real.exp (-t / 2) ≠ 0 := Real.exp_ne_zero _
  have hspos : 0 < 2 * Real.sinh (t / 2) := by
    have h := IndirectMultipliers.Bounds.two_sinh_half_lower t (le_of_lt ht)
    have hp : 0 < t + t ^ 3 / 24 := by positivity
    linarith
  rw [hprod]
  field_simp

/-- The exponential comparison before normalizing by `t = βq`. -/
theorem chiSq_mark_prebound (β q δ : ℝ)
    (hβ : 0 < β) (hq : 0 < q) (hδ : 0 < δ) (hδq : δ ≤ q / 2) :
    bernoulliChiSq (markProb β q) (markProb β (q + δ)) ≤
      Real.exp (-β * q / 2) * (β * δ) ^ 2 /
        (1 - Real.exp (-β * q)) := by
  have hβδ : β * δ ≤ β * (q / 2) :=
    mul_le_mul_of_nonneg_left hδq (le_of_lt hβ)
  have hexp : Real.exp (-β * (q - δ)) ≤ Real.exp (-β * q / 2) :=
    Real.exp_le_exp.mpr (by nlinarith [hβδ])
  have hmark : 0 ≤ 1 - Real.exp (-β * δ) := by
    have harg : -β * δ < 0 := by nlinarith [mul_pos hβ hδ]
    have he := Real.exp_lt_one_iff.mpr harg
    linarith
  have hmark_le : 1 - Real.exp (-β * δ) ≤ β * δ := by
    have he := Real.add_one_le_exp (-β * δ)
    linarith
  have hmark_sq : (1 - Real.exp (-β * δ)) ^ 2 ≤ (β * δ) ^ 2 := by
    have hsum : 0 ≤ β * δ + (1 - Real.exp (-β * δ)) :=
      add_nonneg (le_of_lt (mul_pos hβ hδ)) hmark
    nlinarith [mul_nonneg (sub_nonneg.mpr hmark_le) hsum]
  have hnum : Real.exp (-β * (q - δ)) * (1 - Real.exp (-β * δ)) ^ 2 ≤
      Real.exp (-β * q / 2) * (β * δ) ^ 2 :=
    mul_le_mul hexp hmark_sq (sq_nonneg _) (le_of_lt (Real.exp_pos _))
  have hden0 : 0 < 1 - Real.exp (-β * q) := markProb_pos β q hβ hq
  have hden1 : 0 < 1 - Real.exp (-β * (q + δ)) :=
    markProb_pos β (q + δ) hβ (add_pos hq hδ)
  have hden_le : 1 - Real.exp (-β * q) ≤
      1 - Real.exp (-β * (q + δ)) := by
    have harg : -β * (q + δ) ≤ -β * q := by
      nlinarith [mul_nonneg (le_of_lt hβ) (le_of_lt hδ)]
    have he := Real.exp_le_exp.mpr harg
    linarith
  calc
    bernoulliChiSq (markProb β q) (markProb β (q + δ)) =
        Real.exp (-β * (q - δ)) * (1 - Real.exp (-β * δ)) ^ 2 /
          (1 - Real.exp (-β * (q + δ))) :=
      chiSq_mark_formula β q δ hβ hq hδ
    _ ≤ Real.exp (-β * q / 2) * (β * δ) ^ 2 /
          (1 - Real.exp (-β * (q + δ))) :=
      div_le_div_of_nonneg_right hnum (le_of_lt hden1)
    _ ≤ Real.exp (-β * q / 2) * (β * δ) ^ 2 /
          (1 - Real.exp (-β * q)) :=
      div_le_div_of_nonneg_left (by positivity) hden0 hden_le

/-- One-probe scale-uniform χ² bound from the paper. -/
theorem chiSq_mark_upper (β q δ : ℝ)
    (hβ : 0 < β) (hq : 0 < q) (hδ : 0 < δ) (hδq : δ ≤ q / 2) :
    bernoulliChiSq (markProb β q) (markProb β (q + δ)) ≤
      Real.sqrt 6 * (δ / q) ^ 2 := by
  have ht : 0 < β * q := mul_pos hβ hq
  have hexp : Real.exp (-β * q / 2) / (1 - Real.exp (-β * q)) =
      1 / (2 * Real.sinh (β * q / 2)) := by
    convert exp_survival_sinh (β * q) ht using 1; congr 1 <;> ring
  have hspos : 0 < 2 * Real.sinh (β * q / 2) := by
    have h := IndirectMultipliers.Bounds.two_sinh_half_lower
      (β * q) (le_of_lt ht)
    have hbase : 0 < β * q + (β * q) ^ 3 / 24 := by positivity
    linarith
  have hscale : Real.exp (-β * q / 2) * (β * δ) ^ 2 /
      (1 - Real.exp (-β * q)) =
        (δ / q) ^ 2 * ((β * q) ^ 2 / (2 * Real.sinh (β * q / 2))) := by
    calc
      Real.exp (-β * q / 2) * (β * δ) ^ 2 /
          (1 - Real.exp (-β * q)) =
          (β * δ) ^ 2 *
            (Real.exp (-β * q / 2) / (1 - Real.exp (-β * q))) := by ring
      _ = (β * δ) ^ 2 * (1 / (2 * Real.sinh (β * q / 2))) := by rw [hexp]
      _ = (δ / q) ^ 2 * ((β * q) ^ 2 / (2 * Real.sinh (β * q / 2))) := by
        have hq0 : q ≠ 0 := ne_of_gt hq
        have hs0 : 2 * Real.sinh (β * q / 2) ≠ 0 := ne_of_gt hspos
        field_simp
        ring
  have henvelope := IndirectMultipliers.Bounds.sinh_information_envelope
    (β * q) ht
  calc
    bernoulliChiSq (markProb β q) (markProb β (q + δ)) ≤
        Real.exp (-β * q / 2) * (β * δ) ^ 2 /
          (1 - Real.exp (-β * q)) :=
      chiSq_mark_prebound β q δ hβ hq hδ hδq
    _ = (δ / q) ^ 2 * ((β * q) ^ 2 / (2 * Real.sinh (β * q / 2))) := hscale
    _ ≤ (δ / q) ^ 2 * Real.sqrt 6 :=
      mul_le_mul_of_nonneg_left henvelope (sq_nonneg _)
    _ = Real.sqrt 6 * (δ / q) ^ 2 := by ring

/-- The exact uniform one-probe KL bound, including the paper's constant. -/
theorem KL_mark_upper (β q δ : ℝ)
    (hβ : 0 < β) (hq : 0 < q) (hδ : 0 < δ) (hδq : δ ≤ q / 2) :
    bernoulliKL (markProb β q) (markProb β (q + δ)) ≤
      Real.sqrt 6 * (δ / q) ^ 2 := by
  have hp : 0 < markProb β q := markProb_pos β q hβ hq
  have hr : 0 < markProb β (q + δ) :=
    markProb_pos β (q + δ) hβ (add_pos hq hδ)
  exact (bernoulliKL_le_chiSq _ _ hp (markProb_lt_one β q)
    hr (markProb_lt_one β (q + δ))).trans
      (chiSq_mark_upper β q δ hβ hq hδ hδq)

/-- Algebraic last step of the adaptive-sample lower bound: rearrange the
joint KL lower bound to the paper's exact constant. -/
theorem sample_count_from_joint_KL (n : ℕ) (q δ : ℝ)
    (hq : 0 < q) (hδ : 0 < δ)
    (hjoint : (1 / 2 : ℝ) ≤ (n : ℝ) * Real.sqrt 6 * (δ / q) ^ 2) :
    q ^ 2 / (2 * Real.sqrt 6 * δ ^ 2) ≤ (n : ℝ) := by
  have hs : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hden : 0 < 2 * Real.sqrt 6 * δ ^ 2 := by positivity
  have hsq : q ^ 2 ≤ 2 * (n : ℝ) * Real.sqrt 6 * δ ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hjoint (sq_nonneg q)
    field_simp [hq0] at hh
    nlinarith [hh]
  exact (div_le_iff₀ hden).2 (by nlinarith [hsq])

/-- A finite adaptive binary experiment. At each history node the same
positive scale `β` is used under both price hypotheses. -/
inductive PositivePolicyTree : ℕ → Type
  | leaf : PositivePolicyTree 0
  | node {n : ℕ} (β : ℝ) (hβ : 0 < β)
      (zero one : PositivePolicyTree n) : PositivePolicyTree (n + 1)

private def massP (l : List (ℝ × ℝ)) : ℝ := (l.map Prod.fst).sum
private def massQ (l : List (ℝ × ℝ)) : ℝ := (l.map Prod.snd).sum

private noncomputable def scale (c d : ℝ) (l : List (ℝ × ℝ)) :
    List (ℝ × ℝ) := l.map fun w => (c * w.1, d * w.2)

private theorem massP_scale (c d : ℝ) (l : List (ℝ × ℝ)) :
    massP (scale c d l) = c * massP l := by
  simp only [massP, scale, List.map_map, Function.comp_def,
    List.sum_map_mul_left]

private theorem massQ_scale (c d : ℝ) (l : List (ℝ × ℝ)) :
    massQ (scale c d l) = d * massQ l := by
  simp only [massQ, scale, List.map_map, Function.comp_def,
    List.sum_map_mul_left]

/-- Paired path probabilities under prices `q` and `q+δ`. -/
noncomputable def pairedWeights : {n : ℕ} → PositivePolicyTree n →
    ℝ → ℝ → List (ℝ × ℝ)
  | _, .leaf, _, _ => [(1, 1)]
  | _, .node β _ zero one, q, δ =>
      let p := markProb β q
      let r := markProb β (q + δ)
      scale (1 - p) (1 - r) (pairedWeights zero q δ) ++
        scale p r (pairedWeights one q δ)

theorem pairedWeights_massP (tree : PositivePolicyTree n) (q δ : ℝ) :
    massP (pairedWeights tree q δ) = 1 := by
  induction tree with
  | leaf => simp [pairedWeights, massP]
  | node β hβ zero one ihz iho =>
      change massP (scale (1 - markProb β q) (1 - markProb β (q + δ))
          (pairedWeights zero q δ) ++
        scale (markProb β q) (markProb β (q + δ))
          (pairedWeights one q δ)) = 1
      simp only [massP, List.map_append, List.sum_append]
      change massP (scale (1 - markProb β q) (1 - markProb β (q + δ))
          (pairedWeights zero q δ)) +
        massP (scale (markProb β q) (markProb β (q + δ))
          (pairedWeights one q δ)) = 1
      rw [massP_scale, massP_scale, ihz, iho]
      ring

theorem pairedWeights_massQ (tree : PositivePolicyTree n) (q δ : ℝ) :
    massQ (pairedWeights tree q δ) = 1 := by
  induction tree with
  | leaf => simp [pairedWeights, massQ]
  | node β hβ zero one ihz iho =>
      change massQ (scale (1 - markProb β q) (1 - markProb β (q + δ))
          (pairedWeights zero q δ) ++
        scale (markProb β q) (markProb β (q + δ))
          (pairedWeights one q δ)) = 1
      simp only [massQ, List.map_append, List.sum_append]
      change massQ (scale (1 - markProb β q) (1 - markProb β (q + δ))
          (pairedWeights zero q δ)) +
        massQ (scale (markProb β q) (markProb β (q + δ))
          (pairedWeights one q δ)) = 1
      rw [massQ_scale, massQ_scale, ihz, iho]
      ring

private theorem scale_pos (c d : ℝ) (l : List (ℝ × ℝ))
    (hc : 0 < c) (hd : 0 < d)
    (hl : ∀ w ∈ l, 0 < w.1 ∧ 0 < w.2) :
    ∀ w ∈ scale c d l, 0 < w.1 ∧ 0 < w.2 := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  exact ⟨mul_pos hc (hl v hv).1, mul_pos hd (hl v hv).2⟩

theorem pairedWeights_pos (tree : PositivePolicyTree n) (q δ : ℝ)
    (hq : 0 < q) (hδ : 0 < δ) :
    ∀ w ∈ pairedWeights tree q δ, 0 < w.1 ∧ 0 < w.2 := by
  induction tree with
  | leaf =>
      intro w hw
      simp [pairedWeights] at hw
      rcases hw with rfl
      norm_num
  | node β hβ zero one ihz iho =>
      intro w hw
      change w ∈ scale (1 - markProb β q) (1 - markProb β (q + δ))
          (pairedWeights zero q δ) ++
        scale (markProb β q) (markProb β (q + δ))
          (pairedWeights one q δ) at hw
      rcases List.mem_append.mp hw with hz | ho
      · exact scale_pos _ _ _ (by linarith [markProb_lt_one β q])
          (by linarith [markProb_lt_one β (q + δ)]) ihz w hz
      · exact scale_pos _ _ _ (markProb_pos β q hβ hq)
          (markProb_pos β (q + δ) hβ (add_pos hq hδ)) iho w ho

private noncomputable def klPair (w : ℝ × ℝ) : ℝ :=
  w.1 * Real.log (w.1 / w.2)

/-- KL divergence of a finite paired list of path probabilities. -/
noncomputable def pathKL (l : List (ℝ × ℝ)) : ℝ :=
  (l.map klPair).sum

private theorem klPair_scale (c d : ℝ) (w : ℝ × ℝ)
    (hc : 0 < c) (hd : 0 < d) (hw : 0 < w.1 ∧ 0 < w.2) :
    klPair (c * w.1, d * w.2) =
      c * Real.log (c / d) * w.1 + c * klPair w := by
  have hr : (c * w.1) / (d * w.2) = (c / d) * (w.1 / w.2) := by
    have hd0 : d ≠ 0 := ne_of_gt hd
    have hw0 : w.2 ≠ 0 := ne_of_gt hw.2
    field_simp
  unfold klPair
  rw [hr, Real.log_mul (ne_of_gt (div_pos hc hd))
    (ne_of_gt (div_pos hw.1 hw.2))]
  ring

private theorem pathKL_scale (c d : ℝ) (l : List (ℝ × ℝ))
    (hc : 0 < c) (hd : 0 < d)
    (hl : ∀ w ∈ l, 0 < w.1 ∧ 0 < w.2) :
    pathKL (scale c d l) =
      c * Real.log (c / d) * massP l + c * pathKL l := by
  induction l with
  | nil => simp [pathKL, massP, scale]
  | cons w ws ih =>
      have hw : 0 < w.1 ∧ 0 < w.2 := hl w (by simp)
      have hws : ∀ v ∈ ws, 0 < v.1 ∧ 0 < v.2 := by
        intro v hv
        exact hl v (by simp [hv])
      have ih' := ih hws
      simp only [pathKL, massP, scale, List.map_cons, List.sum_cons] at ih' ⊢
      rw [klPair_scale c d w hc hd hw, ih']
      ring

private theorem pathKL_append (a b : List (ℝ × ℝ)) :
    pathKL (a ++ b) = pathKL a + pathKL b := by
  simp [pathKL, List.map_append, List.sum_append]

/-- Exact KL chain rule at one node of an adaptive binary policy tree. -/
theorem pathKL_node (β : ℝ) (hβ : 0 < β)
    (zero one : PositivePolicyTree n) (q δ : ℝ)
    (hq : 0 < q) (hδ : 0 < δ) :
    pathKL (pairedWeights (.node β hβ zero one) q δ) =
      bernoulliKL (markProb β q) (markProb β (q + δ)) +
        (1 - markProb β q) * pathKL (pairedWeights zero q δ) +
        markProb β q * pathKL (pairedWeights one q δ) := by
  have hp : 0 < markProb β q := markProb_pos β q hβ hq
  have hr : 0 < markProb β (q + δ) :=
    markProb_pos β (q + δ) hβ (add_pos hq hδ)
  have hp1 : markProb β q < 1 := markProb_lt_one β q
  have hr1 : markProb β (q + δ) < 1 := markProb_lt_one β (q + δ)
  have hzpos := pairedWeights_pos zero q δ hq hδ
  have hopos := pairedWeights_pos one q δ hq hδ
  have hzmass := pairedWeights_massP zero q δ
  have homass := pairedWeights_massP one q δ
  change pathKL (scale (1 - markProb β q) (1 - markProb β (q + δ))
      (pairedWeights zero q δ) ++
    scale (markProb β q) (markProb β (q + δ))
      (pairedWeights one q δ)) = _
  rw [pathKL_append]
  rw [pathKL_scale _ _ _ (by linarith) (by linarith) hzpos]
  rw [pathKL_scale _ _ _ hp hr hopos]
  rw [hzmass, homass]
  unfold bernoulliKL
  ring

/-- Adaptive KL chain bound for a common, history-dependent scale policy.
The path distributions are explicit finite binary trees, and `pathKL_node`
proves the chain rule rather than assuming it. -/
theorem adaptive_tree_KL_upper :
    {n : ℕ} → (tree : PositivePolicyTree n) → (q δ : ℝ) →
      0 < q → 0 < δ → δ ≤ q / 2 →
      pathKL (pairedWeights tree q δ) ≤
        (n : ℝ) * Real.sqrt 6 * (δ / q) ^ 2
  | _, .leaf, q, δ, hq, hδ, hδq => by
      simp [pairedWeights, pathKL, klPair]
  | _, .node (n := n) β hβ zero one, q, δ, hq, hδ, hδq => by
      rw [pathKL_node β hβ zero one q δ hq hδ]
      have hp : 0 ≤ markProb β q :=
        le_of_lt (markProb_pos β q hβ hq)
      have hp1 : 0 ≤ 1 - markProb β q := by
        linarith [markProb_lt_one β q]
      have hlocal := KL_mark_upper β q δ hβ hq hδ hδq
      have ihz := adaptive_tree_KL_upper zero q δ hq hδ hδq
      have iho := adaptive_tree_KL_upper one q δ hq hδ hδq
      have hz := mul_le_mul_of_nonneg_left ihz hp1
      have ho := mul_le_mul_of_nonneg_left iho hp
      calc
        bernoulliKL (markProb β q) (markProb β (q + δ)) +
            (1 - markProb β q) * pathKL (pairedWeights zero q δ) +
            markProb β q * pathKL (pairedWeights one q δ) ≤
          Real.sqrt 6 * (δ / q) ^ 2 +
            (1 - markProb β q) *
              ((n : ℝ) * Real.sqrt 6 * (δ / q) ^ 2) +
            markProb β q * ((n : ℝ) * Real.sqrt 6 * (δ / q) ^ 2) := by
          exact add_le_add (add_le_add hlocal hz) ho
        _ = (↑(n + 1) : ℝ) * Real.sqrt 6 * (δ / q) ^ 2 := by
          push_cast
          ring

/-- The elementary scalar inequality used in finite log-sum data processing. -/
private theorem log_sum_term (A B : ℝ) (w : ℝ × ℝ)
    (hA : 0 < A) (hB : 0 < B) (hw : 0 < w.1 ∧ 0 < w.2) :
    w.1 * Real.log (A / B) - klPair w ≤ A * w.2 / B - w.1 := by
  have hr : (A / B) / (w.1 / w.2) = A * w.2 / (B * w.1) := by
    have hB0 : B ≠ 0 := ne_of_gt hB
    have hw10 : w.1 ≠ 0 := ne_of_gt hw.1
    have hw20 : w.2 ≠ 0 := ne_of_gt hw.2
    field_simp
  have hlog : Real.log (A / B) - Real.log (w.1 / w.2) =
      Real.log ((A / B) / (w.1 / w.2)) :=
    (Real.log_div (ne_of_gt (div_pos hA hB))
      (ne_of_gt (div_pos hw.1 hw.2))).symm
  have hbound := Real.log_le_sub_one_of_pos
    (div_pos (div_pos hA hB) (div_pos hw.1 hw.2))
  calc
    w.1 * Real.log (A / B) - klPair w =
        w.1 * (Real.log (A / B) - Real.log (w.1 / w.2)) := by
      unfold klPair
      ring
    _ = w.1 * Real.log ((A / B) / (w.1 / w.2)) := by rw [hlog]
    _ ≤ w.1 * (((A / B) / (w.1 / w.2)) - 1) :=
      mul_le_mul_of_nonneg_left hbound (le_of_lt hw.1)
    _ = A * w.2 / B - w.1 := by
      rw [hr]
      have hB0 : B ≠ 0 := ne_of_gt hB
      have hw10 : w.1 ≠ 0 := ne_of_gt hw.1
      field_simp
      ring

private theorem log_sum_aux (l : List (ℝ × ℝ)) (A B : ℝ)
    (hA : 0 < A) (hB : 0 < B)
    (hl : ∀ w ∈ l, 0 < w.1 ∧ 0 < w.2) :
    massP l * Real.log (A / B) - pathKL l ≤
      A * massQ l / B - massP l := by
  induction l with
  | nil => simp [massP, massQ, pathKL]
  | cons w ws ih =>
      have hw : 0 < w.1 ∧ 0 < w.2 := hl w (by simp)
      have hws : ∀ v ∈ ws, 0 < v.1 ∧ 0 < v.2 := by
        intro v hv
        exact hl v (by simp [hv])
      have hterm := log_sum_term A B w hA hB hw
      have ih' := ih hws
      simp only [massP, massQ, pathKL, List.map_cons, List.sum_cons] at ih' ⊢
      convert add_le_add hterm ih' using 1 <;> ring

/-- Finite log-sum inequality: coarse-graining a positive path list to one
event cannot increase its KL divergence. -/
theorem finite_log_sum (l : List (ℝ × ℝ))
    (hl : ∀ w ∈ l, 0 < w.1 ∧ 0 < w.2)
    (hP : 0 < massP l) (hQ : 0 < massQ l) :
    massP l * Real.log (massP l / massQ l) ≤ pathKL l := by
  have h := log_sum_aux l (massP l) (massQ l) hP hQ hl
  have hcancel : massP l * massQ l / massQ l = massP l := by
    field_simp [ne_of_gt hQ]
  rw [hcancel] at h
  linarith

private theorem massP_append (a b : List (ℝ × ℝ)) :
    massP (a ++ b) = massP a + massP b := by
  simp [massP, List.map_append, List.sum_append]

private theorem massQ_append (a b : List (ℝ × ℝ)) :
    massQ (a ++ b) = massQ a + massQ b := by
  simp [massQ, List.map_append, List.sum_append]

/-- Data processing from a finite positive path law to a binary test event.
`accept` and `reject` form a partition of the path outcomes. -/
theorem finite_test_data_processing (accept reject : List (ℝ × ℝ))
    (ha : ∀ w ∈ accept, 0 < w.1 ∧ 0 < w.2)
    (hr : ∀ w ∈ reject, 0 < w.1 ∧ 0 < w.2)
    (haP : 0 < massP accept) (haQ : 0 < massQ accept)
    (hrP : 0 < massP reject) (hrQ : 0 < massQ reject)
    (hP : massP (accept ++ reject) = 1)
    (hQ : massQ (accept ++ reject) = 1) :
    bernoulliKL (massP accept) (massQ accept) ≤
      pathKL (accept ++ reject) := by
  have hpR : massP reject = 1 - massP accept := by
    rw [massP_append] at hP
    linarith
  have hqR : massQ reject = 1 - massQ accept := by
    rw [massQ_append] at hQ
    linarith
  calc
    bernoulliKL (massP accept) (massQ accept) =
        massP accept * Real.log (massP accept / massQ accept) +
          massP reject * Real.log (massP reject / massQ reject) := by
      unfold bernoulliKL
      rw [hpR, hqR]
    _ ≤ pathKL accept + pathKL reject :=
      add_le_add (finite_log_sum accept ha haP haQ)
        (finite_log_sum reject hr hrP hrQ)
    _ = pathKL (accept ++ reject) := (pathKL_append accept reject).symm

/-- Elementary Gibbs inequality for Bernoulli laws. -/
theorem bernoulliKL_nonneg (p r : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hr1 : r < 1) :
    0 ≤ bernoulliKL p r := by
  have hfirst : p - r ≤ p * Real.log (p / r) := by
    have h := mul_le_mul_of_nonneg_left
      (Real.one_sub_inv_le_log_of_pos (div_pos hp hr)) (le_of_lt hp)
    have heq : p * (1 - (p / r)⁻¹) = p - r := by
      have hp0 : p ≠ 0 := ne_of_gt hp
      have hr0 : r ≠ 0 := ne_of_gt hr
      field_simp
    rw [heq] at h
    exact h
  have hsecond : r - p ≤
      (1 - p) * Real.log ((1 - p) / (1 - r)) := by
    have hcp : 0 < 1 - p := by linarith
    have hcr : 0 < 1 - r := by linarith
    have h := mul_le_mul_of_nonneg_left
      (Real.one_sub_inv_le_log_of_pos (div_pos hcp hcr)) (le_of_lt hcp)
    have heq : (1 - p) * (1 - ((1 - p) / (1 - r))⁻¹) = r - p := by
      have hp0 : 1 - p ≠ 0 := ne_of_gt hcp
      have hr0 : 1 - r ≠ 0 := ne_of_gt hcr
      field_simp
    rw [heq] at h
    exact h
  unfold bernoulliKL
  linarith

/-- Three-point identity for Bernoulli KL divergence. -/
theorem bernoulliKL_three_point (p a r : ℝ)
    (hp : 0 < p) (hp1 : p < 1)
    (ha : 0 < a) (ha1 : a < 1)
    (hr : 0 < r) (hr1 : r < 1) :
    bernoulliKL p r = bernoulliKL p a + bernoulliKL a r +
      (p - a) * (Real.log (a / r) - Real.log ((1 - a) / (1 - r))) := by
  have hcp : 1 - p ≠ 0 := by linarith
  have hca : 1 - a ≠ 0 := by linarith
  have hcr : 1 - r ≠ 0 := by linarith
  unfold bernoulliKL
  rw [Real.log_div (ne_of_gt hp) (ne_of_gt hr),
    Real.log_div hcp hcr,
    Real.log_div (ne_of_gt hp) (ne_of_gt ha),
    Real.log_div hcp hca,
    Real.log_div (ne_of_gt ha) (ne_of_gt hr),
    Real.log_div hca hcr]
  ring

private theorem bernoulli_cross_nonneg (a r : ℝ)
    (_ha : 0 < a) (ha1 : a < 1)
    (hr : 0 < r) (hr1 : r < 1) (hra : r ≤ a) :
    0 ≤ Real.log (a / r) - Real.log ((1 - a) / (1 - r)) := by
  have hfirst : 1 ≤ a / r := by
    apply (le_div_iff₀ hr).2
    linarith
  have hsecond : (1 - a) / (1 - r) ≤ 1 := by
    apply (div_le_iff₀ (by linarith)).2
    linarith
  have hlog1 := Real.log_nonneg hfirst
  have hlog2 := Real.log_nonpos
    (le_of_lt (div_pos (by linarith) (by linarith))) hsecond
  linarith

/-- If `p ≥ a ≥ r`, the three-point identity bounds `D(p‖r)` below by
both `D(a‖r)` and `D(p‖a)`. -/
theorem bernoulliKL_three_point_lower (p a r : ℝ)
    (hp : 0 < p) (hp1 : p < 1)
    (ha : 0 < a) (ha1 : a < 1)
    (hr : 0 < r) (hr1 : r < 1)
    (hpa : a ≤ p) (hra : r ≤ a) :
    bernoulliKL a r ≤ bernoulliKL p r ∧
      bernoulliKL p a ≤ bernoulliKL p r := by
  have hid := bernoulliKL_three_point p a r hp hp1 ha ha1 hr hr1
  have hP := bernoulliKL_nonneg p a hp hp1 ha ha1
  have hR := bernoulliKL_nonneg a r ha ha1 hr hr1
  have hcross := bernoulli_cross_nonneg a r ha ha1 hr hr1 hra
  have hprod : 0 ≤ (p - a) *
      (Real.log (a / r) - Real.log ((1 - a) / (1 - r))) :=
    mul_nonneg (sub_nonneg.mpr hpa) hcross
  constructor <;> linarith

/-- A binary test with error at most one quarter under each hypothesis
has KL divergence at least one half. -/
theorem bernoulliKL_test_lower (p r : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hr1 : r < 1)
    (hpbig : (3 / 4 : ℝ) ≤ p) (hrsmall : r ≤ (1 / 4 : ℝ)) :
    (1 / 2 : ℝ) ≤ bernoulliKL p r := by
  have hmid : bernoulliKL (3 / 4) r ≤ bernoulliKL p r :=
    (bernoulliKL_three_point_lower p (3 / 4) r hp hp1
      (by norm_num) (by norm_num) hr hr1 hpbig (by linarith)).1
  have hbase : bernoulliKL (3 / 4) (1 / 4) ≤ bernoulliKL (3 / 4) r :=
    (bernoulliKL_three_point_lower (3 / 4) (1 / 4) r
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hr hr1 (by norm_num) hrsmall).2
  have hconst : bernoulliKL (3 / 4) (1 / 4) =
      (1 / 2 : ℝ) * Real.log 3 := by
    norm_num [bernoulliKL]
    rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  have hlog3 : (1 : ℝ) < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2
      (lt_trans Real.exp_one_lt_d9 (by norm_num))
  linarith

private theorem massP_perm {a b : List (ℝ × ℝ)} (h : a.Perm b) :
    massP a = massP b := by
  unfold massP
  exact (h.map Prod.fst).sum_eq

private theorem massQ_perm {a b : List (ℝ × ℝ)} (h : a.Perm b) :
    massQ a = massQ b := by
  unfold massQ
  exact (h.map Prod.snd).sum_eq

private theorem pathKL_perm {a b : List (ℝ × ℝ)} (h : a.Perm b) :
    pathKL a = pathKL b := by
  unfold pathKL
  exact (h.map klPair).sum_eq

private theorem massP_pos_of_ne_nil (l : List (ℝ × ℝ))
    (hl : ∀ w ∈ l, 0 < w.1 ∧ 0 < w.2) (hne : l ≠ []) :
    0 < massP l := by
  unfold massP
  apply List.sum_pos
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    exact (hl w hw).1
  · cases l with
    | nil => contradiction
    | cons w ws => simp

private theorem massQ_pos_of_ne_nil (l : List (ℝ × ℝ))
    (hl : ∀ w ∈ l, 0 < w.1 ∧ 0 < w.2) (hne : l ≠ []) :
    0 < massQ l := by
  unfold massQ
  apply List.sum_pos
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    exact (hl w hw).2
  · cases l with
    | nil => contradiction
    | cons w ws => simp

/-- Exact adaptive-scale sample lower bound for a finite binary policy tree.
The lists are the acceptance and rejection events, as a permutation of the
full path law. The test has error at most one quarter under each hypothesis. -/
theorem adaptive_test_sample_lower {n : ℕ} (tree : PositivePolicyTree n)
    (q δ : ℝ) (accept reject : List (ℝ × ℝ))
    (hq : 0 < q) (hδ : 0 < δ) (hδq : δ ≤ q / 2)
    (hperm : (accept ++ reject).Perm (pairedWeights tree q δ))
    (hacceptP : (3 / 4 : ℝ) ≤ massP accept)
    (hacceptQ : massQ accept ≤ (1 / 4 : ℝ)) :
    q ^ 2 / (2 * Real.sqrt 6 * δ ^ 2) ≤ (n : ℝ) := by
  have hpathPos := pairedWeights_pos tree q δ hq hδ
  have hacceptPos : ∀ w ∈ accept, 0 < w.1 ∧ 0 < w.2 := by
    intro w hw
    exact hpathPos w (hperm.mem_iff.mp (List.mem_append.mpr (Or.inl hw)))
  have hrejectPos : ∀ w ∈ reject, 0 < w.1 ∧ 0 < w.2 := by
    intro w hw
    exact hpathPos w (hperm.mem_iff.mp (List.mem_append.mpr (Or.inr hw)))
  have hmassP : massP (accept ++ reject) = 1 := by
    calc
      massP (accept ++ reject) = massP (pairedWeights tree q δ) := massP_perm hperm
      _ = 1 := pairedWeights_massP tree q δ
  have hmassQ : massQ (accept ++ reject) = 1 := by
    calc
      massQ (accept ++ reject) = massQ (pairedWeights tree q δ) := massQ_perm hperm
      _ = 1 := pairedWeights_massQ tree q δ
  have hacceptNE : accept ≠ [] := by
    intro he
    rw [he] at hacceptP
    norm_num [massP] at hacceptP
  have hrejectNE : reject ≠ [] := by
    intro he
    have hqa : massQ accept = 1 := by
      simpa [he, massQ_append, massQ] using hmassQ
    linarith
  have hAP : 0 < massP accept := by linarith
  have hAQ : 0 < massQ accept :=
    massQ_pos_of_ne_nil accept hacceptPos hacceptNE
  have hRP : 0 < massP reject :=
    massP_pos_of_ne_nil reject hrejectPos hrejectNE
  have hRQ : 0 < massQ reject := by
    rw [massQ_append] at hmassQ
    linarith
  have hAP1 : massP accept < 1 := by
    rw [massP_append] at hmassP
    linarith
  have hAQ1 : massQ accept < 1 := by linarith
  have htest : (1 / 2 : ℝ) ≤ bernoulliKL (massP accept) (massQ accept) :=
    bernoulliKL_test_lower _ _ hAP hAP1 hAQ hAQ1 hacceptP hacceptQ
  have hprocess := finite_test_data_processing accept reject hacceptPos hrejectPos
    hAP hAQ hRP hRQ hmassP hmassQ
  have hupper := adaptive_tree_KL_upper tree q δ hq hδ hδq
  have hpaths := pathKL_perm hperm
  have hjoint : (1 / 2 : ℝ) ≤
      (n : ℝ) * Real.sqrt 6 * (δ / q) ^ 2 := by
    linarith
  exact sample_count_from_joint_KL n q δ hq hδ hjoint

/-- The lower-bound constant in the paper's fixed-confidence corollary,
specialized to prices `Q/2` and `Q/2 + 3ε`. -/
theorem fixed_confidence_sample_lower {n : ℕ} (tree : PositivePolicyTree n)
    (Q ε : ℝ) (accept reject : List (ℝ × ℝ))
    (hQ : 0 < Q) (hε : 0 < ε) (hεQ : ε ≤ Q / 12)
    (hperm : (accept ++ reject).Perm
      (pairedWeights tree (Q / 2) (3 * ε)))
    (hacceptP : (3 / 4 : ℝ) ≤ massP accept)
    (hacceptQ : massQ accept ≤ (1 / 4 : ℝ)) :
    Q ^ 2 / (72 * Real.sqrt 6 * ε ^ 2) ≤ (n : ℝ) := by
  have hbase := adaptive_test_sample_lower tree (Q / 2) (3 * ε)
    accept reject (by linarith) (by positivity) (by linarith)
    hperm hacceptP hacceptQ
  have hs : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have he : ε ≠ 0 := ne_of_gt hε
  have heq : (Q / 2) ^ 2 /
      (2 * Real.sqrt 6 * (3 * ε) ^ 2) =
      Q ^ 2 / (72 * Real.sqrt 6 * ε ^ 2) := by
    field_simp
    ring
  rw [heq] at hbase
  exact hbase

/-- Joint law of a finite random seed and the binary observations. The seed
chooses a deterministic adaptive policy tree before the experiment; its
weight is the same under both price hypotheses. -/
noncomputable def mixedWeights {n : ℕ} :
    List (ℝ × PositivePolicyTree n) → ℝ → ℝ → List (ℝ × ℝ)
  | [], _, _ => []
  | (c, tree) :: seeds, q, δ =>
      scale c c (pairedWeights tree q δ) ++ mixedWeights seeds q δ

theorem mixedWeights_massP {n : ℕ}
    (seeds : List (ℝ × PositivePolicyTree n)) (q δ : ℝ) :
    massP (mixedWeights seeds q δ) = (seeds.map Prod.fst).sum := by
  induction seeds with
  | nil => simp [mixedWeights, massP]
  | cons seed seeds ih =>
      obtain ⟨c, tree⟩ := seed
      change massP (scale c c (pairedWeights tree q δ) ++ mixedWeights seeds q δ) = _
      rw [massP_append, massP_scale, pairedWeights_massP, ih]
      simp

theorem mixedWeights_massQ {n : ℕ}
    (seeds : List (ℝ × PositivePolicyTree n)) (q δ : ℝ) :
    massQ (mixedWeights seeds q δ) = (seeds.map Prod.fst).sum := by
  induction seeds with
  | nil => simp [mixedWeights, massQ]
  | cons seed seeds ih =>
      obtain ⟨c, tree⟩ := seed
      change massQ (scale c c (pairedWeights tree q δ) ++ mixedWeights seeds q δ) = _
      rw [massQ_append, massQ_scale, pairedWeights_massQ, ih]
      simp

theorem mixedWeights_pos {n : ℕ}
    (seeds : List (ℝ × PositivePolicyTree n)) (q δ : ℝ)
    (hseeds : ∀ seed ∈ seeds, 0 < seed.1)
    (hq : 0 < q) (hδ : 0 < δ) :
    ∀ w ∈ mixedWeights seeds q δ, 0 < w.1 ∧ 0 < w.2 := by
  induction seeds with
  | nil => simp [mixedWeights]
  | cons seed seeds ih =>
      obtain ⟨c, tree⟩ := seed
      have hc : 0 < c := hseeds (c, tree) (by simp)
      have htail : ∀ seed ∈ seeds, 0 < seed.1 := by
        intro seed hmem
        exact hseeds seed (by simp [hmem])
      intro w hw
      change w ∈ scale c c (pairedWeights tree q δ) ++
        mixedWeights seeds q δ at hw
      rcases List.mem_append.mp hw with hfirst | hrest
      · exact scale_pos c c _ hc hc
          (pairedWeights_pos tree q δ hq hδ) w hfirst
      · exact ih htail w hrest

/-- KL bound for the joint random seed and observation path. It is weighted
by total seed mass, so normalized seeds give the same constant as one tree. -/
theorem mixedWeights_KL_upper {n : ℕ}
    (seeds : List (ℝ × PositivePolicyTree n)) (q δ : ℝ)
    (hseeds : ∀ seed ∈ seeds, 0 < seed.1)
    (hq : 0 < q) (hδ : 0 < δ) (hδq : δ ≤ q / 2) :
    pathKL (mixedWeights seeds q δ) ≤
      (seeds.map Prod.fst).sum *
        ((n : ℝ) * Real.sqrt 6 * (δ / q) ^ 2) := by
  induction seeds with
  | nil => simp [mixedWeights, pathKL]
  | cons seed seeds ih =>
      obtain ⟨c, tree⟩ := seed
      have hc : 0 < c := hseeds (c, tree) (by simp)
      have htail : ∀ seed ∈ seeds, 0 < seed.1 := by
        intro seed hmem
        exact hseeds seed (by simp [hmem])
      have htree := adaptive_tree_KL_upper tree q δ hq hδ hδq
      have htree' := mul_le_mul_of_nonneg_left htree (le_of_lt hc)
      have hrest := ih htail
      change pathKL (scale c c (pairedWeights tree q δ) ++
        mixedWeights seeds q δ) ≤ _
      rw [pathKL_append, pathKL_scale c c _ hc hc
        (pairedWeights_pos tree q δ hq hδ)]
      rw [div_self (ne_of_gt hc), Real.log_one, pairedWeights_massP]
      simp only [mul_one, mul_zero, zero_mul, zero_add]
      calc
        c * pathKL (pairedWeights tree q δ) +
            pathKL (mixedWeights seeds q δ) ≤
          c * ((n : ℝ) * Real.sqrt 6 * (δ / q) ^ 2) +
            (seeds.map Prod.fst).sum *
              ((n : ℝ) * Real.sqrt 6 * (δ / q) ^ 2) :=
          add_le_add htree' hrest
        _ = ((c, tree) :: seeds |>.map Prod.fst).sum *
            ((n : ℝ) * Real.sqrt 6 * (δ / q) ^ 2) := by
          simp [add_mul]

/-- Any positive finite path law with total mass one under both hypotheses
must have KL at least one half if a binary test errs at most one quarter. -/
theorem finite_test_KL_lower (law accept reject : List (ℝ × ℝ))
    (hlaw : ∀ w ∈ law, 0 < w.1 ∧ 0 < w.2)
    (hperm : (accept ++ reject).Perm law)
    (hmassP : massP law = 1) (hmassQ : massQ law = 1)
    (hacceptP : (3 / 4 : ℝ) ≤ massP accept)
    (hacceptQ : massQ accept ≤ (1 / 4 : ℝ)) :
    (1 / 2 : ℝ) ≤ pathKL law := by
  have hacceptPos : ∀ w ∈ accept, 0 < w.1 ∧ 0 < w.2 := by
    intro w hw
    exact hlaw w (hperm.mem_iff.mp (List.mem_append.mpr (Or.inl hw)))
  have hrejectPos : ∀ w ∈ reject, 0 < w.1 ∧ 0 < w.2 := by
    intro w hw
    exact hlaw w (hperm.mem_iff.mp (List.mem_append.mpr (Or.inr hw)))
  have hP : massP (accept ++ reject) = 1 := by
    rw [massP_perm hperm, hmassP]
  have hQ : massQ (accept ++ reject) = 1 := by
    rw [massQ_perm hperm, hmassQ]
  have hacceptNE : accept ≠ [] := by
    intro he
    rw [he] at hacceptP
    norm_num [massP] at hacceptP
  have hrejectNE : reject ≠ [] := by
    intro he
    have hqa : massQ accept = 1 := by
      simpa [he, massQ_append, massQ] using hQ
    linarith
  have hAP : 0 < massP accept := by linarith
  have hAQ : 0 < massQ accept :=
    massQ_pos_of_ne_nil accept hacceptPos hacceptNE
  have hRP : 0 < massP reject :=
    massP_pos_of_ne_nil reject hrejectPos hrejectNE
  have hRQ : 0 < massQ reject := by
    rw [massQ_append] at hQ
    linarith
  have hAP1 : massP accept < 1 := by
    rw [massP_append] at hP
    linarith
  have hAQ1 : massQ accept < 1 := by linarith
  have htest : (1 / 2 : ℝ) ≤ bernoulliKL (massP accept) (massQ accept) :=
    bernoulliKL_test_lower _ _ hAP hAP1 hAQ hAQ1 hacceptP hacceptQ
  have hprocess := finite_test_data_processing accept reject hacceptPos hrejectPos
    hAP hAQ hRP hRQ hP hQ
  have hpaths := pathKL_perm hperm
  linarith

/-- The exact sample lower bound also holds for a finite hypothesis-independent
random seed selecting a deterministic adaptive scale policy. The seed is
included in the joint path law, so tests may even observe it. -/
theorem mixed_policy_sample_lower {n : ℕ}
    (seeds : List (ℝ × PositivePolicyTree n))
    (q δ : ℝ) (accept reject : List (ℝ × ℝ))
    (hseeds : ∀ seed ∈ seeds, 0 < seed.1)
    (hseedMass : (seeds.map Prod.fst).sum = 1)
    (hq : 0 < q) (hδ : 0 < δ) (hδq : δ ≤ q / 2)
    (hperm : (accept ++ reject).Perm (mixedWeights seeds q δ))
    (hacceptP : (3 / 4 : ℝ) ≤ massP accept)
    (hacceptQ : massQ accept ≤ (1 / 4 : ℝ)) :
    q ^ 2 / (2 * Real.sqrt 6 * δ ^ 2) ≤ (n : ℝ) := by
  have hP : massP (mixedWeights seeds q δ) = 1 := by
    rw [mixedWeights_massP, hseedMass]
  have hQ : massQ (mixedWeights seeds q δ) = 1 := by
    rw [mixedWeights_massQ, hseedMass]
  have htest : (1 / 2 : ℝ) ≤ pathKL (mixedWeights seeds q δ) :=
    finite_test_KL_lower _ accept reject
      (mixedWeights_pos seeds q δ hseeds hq hδ)
      hperm hP hQ hacceptP hacceptQ
  have hupper := mixedWeights_KL_upper seeds q δ hseeds hq hδ hδq
  rw [hseedMass, one_mul] at hupper
  have hjoint : (1 / 2 : ℝ) ≤
      (n : ℝ) * Real.sqrt 6 * (δ / q) ^ 2 := by
    linarith
  exact sample_count_from_joint_KL n q δ hq hδ hjoint

end IndirectMultipliers.AdaptiveBinary
