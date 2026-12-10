import IndirectMultipliers.AdaptiveBinary
import IndirectMultipliers.AdaptiveRandomMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Continuous mixtures of finite adaptive binary experiments. -/

namespace IndirectMultipliers.AdaptiveBinary

open MeasureTheory

private noncomputable def tilted (r : ℝ) : ℝ := 9 * r / (1 + 8 * r)

private theorem tilted_pos (r : ℝ) (hr : 0 < r) : 0 < tilted r := by
  dsimp [tilted]
  positivity

private theorem tilted_lt_one (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    tilted r < 1 := by
  dsimp [tilted]
  apply (div_lt_one (by linarith)).2
  linarith

private theorem one_sub_tilted (r : ℝ) (hr : 0 < r) :
    1 - tilted r = (1 - r) / (1 + 8 * r) := by
  dsimp [tilted]
  field_simp
  ring

/-- A linear variational lower bound for binary KL, tuned to the test errors
`P(accept) ≥ 3/4`, `Q(accept) ≤ 1/4`. -/
theorem bernoulliKL_linear_lower (p r : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hr1 : r < 1) :
    p * Real.log 9 - Real.log 3 - (8 / 3 : ℝ) * (r - 1 / 4) ≤
      bernoulliKL p r := by
  let a := tilted r
  let d := 1 + 8 * r
  have hd : 0 < d := by dsimp [d]; linarith
  have ha : 0 < a := tilted_pos r hr
  have ha1 : a < 1 := tilted_lt_one r hr hr1
  have h1a : 1 - a = (1 - r) / d := one_sub_tilted r hr
  have hloga : Real.log a = Real.log 9 + Real.log r - Real.log d := by
    dsimp [a, tilted]
    rw [Real.log_div (by positivity : 9 * r ≠ 0) (ne_of_gt hd)]
    rw [Real.log_mul (by norm_num : (9 : ℝ) ≠ 0) (ne_of_gt hr)]
  have hlog1a : Real.log (1 - a) = Real.log (1 - r) - Real.log d := by
    rw [h1a, Real.log_div (by linarith : 1 - r ≠ 0) (ne_of_gt hd)]
  have hidentity : bernoulliKL p r =
      bernoulliKL p a + p * Real.log 9 - Real.log d := by
    unfold bernoulliKL
    rw [Real.log_div (ne_of_gt hp) (ne_of_gt hr),
      Real.log_div (by linarith : 1 - p ≠ 0) (by linarith : 1 - r ≠ 0),
      Real.log_div (ne_of_gt hp) (ne_of_gt ha),
      Real.log_div (by linarith : 1 - p ≠ 0) (by linarith : 1 - a ≠ 0)]
    rw [hloga, hlog1a]
    ring
  have hlog : Real.log d ≤ Real.log 3 + (8 / 3 : ℝ) * (r - 1 / 4) := by
    have hx : 0 < d / 3 := by positivity
    have hh := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div (ne_of_gt hd) (by norm_num : (3 : ℝ) ≠ 0)] at hh
    dsimp [d] at *
    linarith
  have hnonneg := bernoulliKL_nonneg p a hp hp1 ha ha1
  rw [hidentity]
  linarith

def pmass (l : List (ℝ × ℝ)) : ℝ := (l.map Prod.fst).sum
def qmass (l : List (ℝ × ℝ)) : ℝ := (l.map Prod.snd).sum

private theorem pmass_append (a b : List (ℝ × ℝ)) :
    pmass (a ++ b) = pmass a + pmass b := by
  simp [pmass, List.map_append, List.sum_append]

private theorem qmass_append (a b : List (ℝ × ℝ)) :
    qmass (a ++ b) = qmass a + qmass b := by
  simp [qmass, List.map_append, List.sum_append]

private theorem pmass_pos (l : List (ℝ × ℝ))
    (hl : ∀ w ∈ l, 0 < w.1 ∧ 0 < w.2) (hne : l ≠ []) :
    0 < pmass l := by
  unfold pmass
  apply List.sum_pos
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    exact (hl w hw).1
  · cases l with
    | nil => contradiction
    | cons _ _ => simp

private theorem qmass_pos (l : List (ℝ × ℝ))
    (hl : ∀ w ∈ l, 0 < w.1 ∧ 0 < w.2) (hne : l ≠ []) :
    0 < qmass l := by
  unfold qmass
  apply List.sum_pos
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    exact (hl w hw).2
  · cases l with
    | nil => contradiction
    | cons _ _ => simp

private theorem pmass_nonneg (l : List (ℝ × ℝ))
    (hl : ∀ w ∈ l, 0 < w.1 ∧ 0 < w.2) : 0 ≤ pmass l := by
  by_cases h : l = []
  · simp [h, pmass]
  · exact (pmass_pos l hl h).le

private theorem qmass_nonneg (l : List (ℝ × ℝ))
    (hl : ∀ w ∈ l, 0 < w.1 ∧ 0 < w.2) : 0 ≤ qmass l := by
  by_cases h : l = []
  · simp [h, qmass]
  · exact (qmass_pos l hl h).le

private theorem pmass_perm {a b : List (ℝ × ℝ)} (h : a.Perm b) :
    pmass a = pmass b := by
  unfold pmass
  exact (h.map Prod.fst).sum_eq

private theorem qmass_perm {a b : List (ℝ × ℝ)} (h : a.Perm b) :
    qmass a = qmass b := by
  unfold qmass
  exact (h.map Prod.snd).sum_eq

private theorem pathKL_perm' {a b : List (ℝ × ℝ)} (h : a.Perm b) :
    pathKL a = pathKL b := by
  unfold pathKL
  exact (h.map _).sum_eq

private theorem pathKL_nonneg' {n : ℕ} (tree : PositivePolicyTree n)
    (q δ : ℝ) (hq : 0 < q) (hδ : 0 < δ) :
    0 ≤ pathKL (pairedWeights tree q δ) := by
  have h := finite_log_sum (pairedWeights tree q δ)
    (pairedWeights_pos tree q δ hq hδ)
    (by rw [pairedWeights_massP]; norm_num)
    (by rw [pairedWeights_massQ]; norm_num)
  simpa [pairedWeights_massP, pairedWeights_massQ] using h

private theorem test_mass_bounds {n : ℕ} (tree : PositivePolicyTree n)
    (q δ : ℝ) (accept reject : List (ℝ × ℝ))
    (hq : 0 < q) (hδ : 0 < δ)
    (hperm : (accept ++ reject).Perm (pairedWeights tree q δ)) :
    0 ≤ pmass accept ∧ pmass accept ≤ 1 ∧
      0 ≤ qmass accept ∧ qmass accept ≤ 1 := by
  have hpos := pairedWeights_pos tree q δ hq hδ
  have hAPos : ∀ w ∈ accept, 0 < w.1 ∧ 0 < w.2 := by
    intro w hw
    exact hpos w (hperm.mem_iff.mp (List.mem_append.mpr (Or.inl hw)))
  have hRPos : ∀ w ∈ reject, 0 < w.1 ∧ 0 < w.2 := by
    intro w hw
    exact hpos w (hperm.mem_iff.mp (List.mem_append.mpr (Or.inr hw)))
  have hP : pmass accept + pmass reject = 1 := by
    rw [← pmass_append, pmass_perm hperm]
    exact pairedWeights_massP tree q δ
  have hQ : qmass accept + qmass reject = 1 := by
    rw [← qmass_append, qmass_perm hperm]
    exact pairedWeights_massQ tree q δ
  have hAP := pmass_nonneg accept hAPos
  have hAQ := qmass_nonneg accept hAPos
  have hRP := pmass_nonneg reject hRPos
  have hRQ := qmass_nonneg reject hRPos
  constructor
  · exact hAP
  constructor
  · linarith
  constructor
  · exact hAQ
  · linarith

theorem tree_test_linear_KL_lower {n : ℕ} (tree : PositivePolicyTree n)
    (q δ : ℝ) (accept reject : List (ℝ × ℝ))
    (hq : 0 < q) (hδ : 0 < δ)
    (hperm : (accept ++ reject).Perm (pairedWeights tree q δ)) :
    pmass accept * Real.log 9 - Real.log 3 -
      (8 / 3 : ℝ) * (qmass accept - 1 / 4) ≤
        pathKL (pairedWeights tree q δ) := by
  have hpos := pairedWeights_pos tree q δ hq hδ
  have hAPos : ∀ w ∈ accept, 0 < w.1 ∧ 0 < w.2 := by
    intro w hw
    exact hpos w (hperm.mem_iff.mp (List.mem_append.mpr (Or.inl hw)))
  have hRPos : ∀ w ∈ reject, 0 < w.1 ∧ 0 < w.2 := by
    intro w hw
    exact hpos w (hperm.mem_iff.mp (List.mem_append.mpr (Or.inr hw)))
  have hP : pmass accept + pmass reject = 1 := by
    rw [← pmass_append, pmass_perm hperm]
    exact pairedWeights_massP tree q δ
  have hQ : qmass accept + qmass reject = 1 := by
    rw [← qmass_append, qmass_perm hperm]
    exact pairedWeights_massQ tree q δ
  have hKL0 := pathKL_nonneg' tree q δ hq hδ
  by_cases hA : accept = []
  · subst accept
    have hlog3 : (1 : ℝ) < Real.log 3 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).2
        (lt_trans Real.exp_one_lt_d9 (by norm_num))
    simp only [pmass, qmass, List.map_nil, List.sum_nil] at *
    linarith
  by_cases hR : reject = []
  · subst reject
    have hlog3 : Real.log 3 ≤ (2 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (3 : ℝ))
      norm_num at h ⊢
      exact h
    have hlog9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 * 3 by norm_num,
        Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num)]
      ring
    simp only [pmass, qmass, List.map_nil, List.sum_nil, add_zero] at hP hQ
    change pmass accept = 1 at hP
    change qmass accept = 1 at hQ
    rw [hP, hQ, hlog9]
    linarith
  have hAP : 0 < pmass accept := pmass_pos accept hAPos hA
  have hAQ : 0 < qmass accept := qmass_pos accept hAPos hA
  have hRP : 0 < pmass reject := pmass_pos reject hRPos hR
  have hRQ : 0 < qmass reject := qmass_pos reject hRPos hR
  have hAP1 : pmass accept < 1 := by linarith
  have hAQ1 : qmass accept < 1 := by linarith
  have hdata : bernoulliKL (pmass accept) (qmass accept) ≤
      pathKL (accept ++ reject) := by
    apply finite_test_data_processing accept reject hAPos hRPos
      hAP hAQ hRP hRQ
    · change pmass (accept ++ reject) = 1
      simpa [pmass_append] using hP
    · change qmass (accept ++ reject) = 1
      simpa [qmass_append] using hQ
  have hlin := bernoulliKL_linear_lower (pmass accept) (qmass accept)
    hAP hAP1 hAQ hAQ1
  rw [pathKL_perm' hperm] at hdata
  exact hlin.trans hdata

/-- The adaptive sample lower bound for an arbitrary hypothesis-independent
random seed. Each seed determines a deterministic history-dependent policy
tree and a test partition of its binary paths. The seed can have a continuous
law. Integrability of the induced finite-path observables is explicit. -/
theorem randomized_seed_test_sample_lower {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (tree : Ω → PositivePolicyTree n)
    (q δ : ℝ)
    (accept reject : Ω → List (ℝ × ℝ))
    (hq : 0 < q) (hδ : 0 < δ) (hδq : δ ≤ q / 2)
    (hperm : ∀ ω, (accept ω ++ reject ω).Perm
      (pairedWeights (tree ω) q δ))
    (hIntKL : Integrable (fun ω =>
      pathKL (pairedWeights (tree ω) q δ)) ρ)
    (hIntP : Integrable (fun ω => pmass (accept ω)) ρ)
    (hIntQ : Integrable (fun ω => qmass (accept ω)) ρ)
    (hP : (3 / 4 : ℝ) ≤ ∫ ω, pmass (accept ω) ∂ρ)
    (hQ : (∫ ω, qmass (accept ω) ∂ρ) ≤ (1 / 4 : ℝ)) :
    q ^ 2 / (2 * Real.sqrt 6 * δ ^ 2) ≤ (n : ℝ) := by
  let P : ℝ := ∫ ω, pmass (accept ω) ∂ρ
  let Q : ℝ := ∫ ω, qmass (accept ω) ∂ρ
  let K : ℝ := ∫ ω, pathKL (pairedWeights (tree ω) q δ) ∂ρ
  have hIntL : Integrable (fun ω =>
      pmass (accept ω) * Real.log 9 - Real.log 3 -
        (8 / 3 : ℝ) * (qmass (accept ω) - 1 / 4)) ρ := by
    exact ((hIntP.mul_const _).sub (integrable_const _)).sub
      ((hIntQ.sub (integrable_const _)).const_mul _)
  have hpoint (ω : Ω) :
      pmass (accept ω) * Real.log 9 - Real.log 3 -
        (8 / 3 : ℝ) * (qmass (accept ω) - 1 / 4) ≤
      pathKL (pairedWeights (tree ω) q δ) :=
    tree_test_linear_KL_lower (tree ω) q δ (accept ω) (reject ω)
      hq hδ (hperm ω)
  have hlin := integral_mono hIntL hIntKL hpoint
  have hIntPterm := hIntP.mul_const (Real.log 9)
  have hIntQsub := hIntQ.sub (integrable_const (1 / 4 : ℝ))
  have hIntQterm := hIntQsub.const_mul (8 / 3 : ℝ)
  have hlin' : P * Real.log 9 - Real.log 3 -
      (8 / 3 : ℝ) * (Q - 1 / 4) ≤ K := by
    have hEq : (∫ ω,
        pmass (accept ω) * Real.log 9 - Real.log 3 -
          (8 / 3 : ℝ) * (qmass (accept ω) - 1 / 4) ∂ρ) =
        P * Real.log 9 - Real.log 3 -
          (8 / 3 : ℝ) * (Q - 1 / 4) := by
      have hOuter : (∫ ω,
          pmass (accept ω) * Real.log 9 - Real.log 3 -
            (8 / 3 : ℝ) * (qmass (accept ω) - 1 / 4) ∂ρ) =
          (∫ ω, pmass (accept ω) * Real.log 9 - Real.log 3 ∂ρ) -
          (∫ ω, (8 / 3 : ℝ) * (qmass (accept ω) - 1 / 4) ∂ρ) :=
        integral_sub (hIntPterm.sub (integrable_const (Real.log 3))) hIntQterm
      rw [hOuter]
      rw [integral_sub hIntPterm (integrable_const (Real.log 3))]
      rw [integral_mul_const, integral_const, integral_const_mul]
      rw [integral_sub hIntQ (integrable_const _), integral_const]
      simp [P, Q, measureReal_def]
    rw [hEq] at hlin
    exact hlin
  have hlog3 : (1 : ℝ) < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2
      (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 * 3 by norm_num,
      Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num)]
    ring
  have hPterm : (3 / 4 : ℝ) * Real.log 9 ≤ P * Real.log 9 :=
    mul_le_mul_of_nonneg_right hP (by rw [hlog9]; linarith)
  have hK : (1 / 2 : ℝ) ≤ K := by
    rw [hlog9] at hlin' hPterm
    nlinarith
  have hupper : K ≤ (n : ℝ) * Real.sqrt 6 * (δ / q) ^ 2 := by
    have h := integral_mono hIntKL (integrable_const _)
      (fun ω => adaptive_tree_KL_upper (tree ω) q δ hq hδ hδq)
    simpa [K] using h
  exact sample_count_from_joint_KL n q δ hq hδ (hK.trans hupper)

/-- A single hypothesis-independent random seed and the prior Boolean
observation history determine every scale choice. This converts the policy
functions into the deterministic decision tree realized by that seed. -/
def treeFromSeed {Ω : Type*} (β : Ω → List Bool → ℝ)
    (hβ : ∀ ω history, 0 < β ω history) :
    (n : ℕ) → Ω → List Bool → PositivePolicyTree n
  | 0, _, _ => .leaf
  | n + 1, ω, history =>
      .node (β ω history) (hβ ω history)
        (treeFromSeed β hβ n ω (history ++ [false]))
        (treeFromSeed β hβ n ω (history ++ [true]))

theorem seeded_history_policy_sample_lower {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (β : Ω → List Bool → ℝ)
    (hβ : ∀ ω history, 0 < β ω history)
    (q δ : ℝ)
    (accept reject : Ω → List (ℝ × ℝ))
    (hq : 0 < q) (hδ : 0 < δ) (hδq : δ ≤ q / 2)
    (hperm : ∀ ω, (accept ω ++ reject ω).Perm
      (pairedWeights (treeFromSeed β hβ n ω []) q δ))
    (hIntKL : Integrable (fun ω =>
      pathKL (pairedWeights (treeFromSeed β hβ n ω []) q δ)) ρ)
    (hIntP : Integrable (fun ω => pmass (accept ω)) ρ)
    (hIntQ : Integrable (fun ω => qmass (accept ω)) ρ)
    (hP : (3 / 4 : ℝ) ≤ ∫ ω, pmass (accept ω) ∂ρ)
    (hQ : (∫ ω, qmass (accept ω) ∂ρ) ≤ (1 / 4 : ℝ)) :
    q ^ 2 / (2 * Real.sqrt 6 * δ ^ 2) ≤ (n : ℝ) :=
  randomized_seed_test_sample_lower ρ
    (fun ω => treeFromSeed β hβ n ω []) q δ accept reject
    hq hδ hδq hperm hIntKL hIntP hIntQ hP hQ

private theorem integrable_of_measurable_bounds {Ω : Type*}
    [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (f : Ω → ℝ) (C : ℝ) (hf : Measurable f)
    (h0 : ∀ ω, 0 ≤ f ω) (hC : ∀ ω, f ω ≤ C) : Integrable f ρ := by
  have hbd : ∀ᵐ ω ∂(ρ.restrict Set.univ), ‖f ω‖ ≤ C :=
    Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]
      exact hC ω
  have hOn := Measure.integrableOn_of_bounded (μ := ρ) (s := Set.univ)
    (by simp) hf.aestronglyMeasurable hbd
  simpa using hOn

/-- Measurability suffices for the integrability hypotheses of the arbitrary
seed theorem, since all relevant finite-path observables are uniformly
bounded. -/
theorem randomized_seed_test_sample_lower_measurable {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (tree : Ω → PositivePolicyTree n)
    (q δ : ℝ)
    (accept reject : Ω → List (ℝ × ℝ))
    (hq : 0 < q) (hδ : 0 < δ) (hδq : δ ≤ q / 2)
    (hperm : ∀ ω, (accept ω ++ reject ω).Perm
      (pairedWeights (tree ω) q δ))
    (hMeasKL : Measurable (fun ω =>
      pathKL (pairedWeights (tree ω) q δ)))
    (hMeasP : Measurable (fun ω => pmass (accept ω)))
    (hMeasQ : Measurable (fun ω => qmass (accept ω)))
    (hP : (3 / 4 : ℝ) ≤ ∫ ω, pmass (accept ω) ∂ρ)
    (hQ : (∫ ω, qmass (accept ω) ∂ρ) ≤ (1 / 4 : ℝ)) :
    q ^ 2 / (2 * Real.sqrt 6 * δ ^ 2) ≤ (n : ℝ) := by
  have hIntKL : Integrable (fun ω =>
      pathKL (pairedWeights (tree ω) q δ)) ρ := by
    apply integrable_of_measurable_bounds ρ _ _ hMeasKL
    · intro ω
      exact pathKL_nonneg' (tree ω) q δ hq hδ
    · intro ω
      exact adaptive_tree_KL_upper (tree ω) q δ hq hδ hδq
  have hIntP : Integrable (fun ω => pmass (accept ω)) ρ := by
    apply integrable_of_measurable_bounds ρ _ 1 hMeasP
    · intro ω
      exact (test_mass_bounds (tree ω) q δ (accept ω) (reject ω)
        hq hδ (hperm ω)).1
    · intro ω
      exact (test_mass_bounds (tree ω) q δ (accept ω) (reject ω)
        hq hδ (hperm ω)).2.1
  have hIntQ : Integrable (fun ω => qmass (accept ω)) ρ := by
    apply integrable_of_measurable_bounds ρ _ 1 hMeasQ
    · intro ω
      exact (test_mass_bounds (tree ω) q δ (accept ω) (reject ω)
        hq hδ (hperm ω)).2.2.1
    · intro ω
      exact (test_mass_bounds (tree ω) q δ (accept ω) (reject ω)
        hq hδ (hperm ω)).2.2.2
  exact randomized_seed_test_sample_lower ρ tree q δ accept reject
    hq hδ hδq hperm hIntKL hIntP hIntQ hP hQ

noncomputable def accepts (threshold : ℝ) (x : (ℝ × ℝ) × ℝ) : Bool :=
  decide (x.2 < threshold)

noncomputable def acceptedWeights (weights : List (ℝ × ℝ))
    (estimates : List ℝ) (threshold : ℝ) : List (ℝ × ℝ) :=
  ((weights.zip estimates).filter (accepts threshold)).map Prod.fst

noncomputable def rejectedWeights (weights : List (ℝ × ℝ))
    (estimates : List ℝ) (threshold : ℝ) : List (ℝ × ℝ) :=
  ((weights.zip estimates).filter (fun x => !(accepts threshold x))).map Prod.fst

private theorem accepted_rejected_perm (weights : List (ℝ × ℝ))
    (estimates : List ℝ) (threshold : ℝ)
    (hlen : weights.length ≤ estimates.length) :
    (acceptedWeights weights estimates threshold ++
      rejectedWeights weights estimates threshold).Perm weights := by
  unfold acceptedWeights rejectedWeights
  rw [← List.map_append]
  have hpart := List.filter_append_perm (accepts threshold)
    (weights.zip estimates)
  have hmap := hpart.map Prod.fst
  simpa [List.map_fst_zip hlen] using hmap

noncomputable def goodPWeight (weights : List (ℝ × ℝ))
    (estimates : List ℝ) (q ε : ℝ) : ℝ :=
  (((weights.zip estimates).filter
    (fun x => decide (|x.2 - q| ≤ ε))).map (fun x => x.1.1)).sum

noncomputable def goodQWeight (weights : List (ℝ × ℝ))
    (estimates : List ℝ) (q δ ε : ℝ) : ℝ :=
  (((weights.zip estimates).filter
    (fun x => decide (|x.2 - (q + δ)| ≤ ε))).map (fun x => x.1.2)).sum

private theorem filter_weight_le {α : Type*}
    (l : List α) (w : α → ℝ) (good selected : α → Bool)
    (hw : ∀ x ∈ l, 0 ≤ w x)
    (himp : ∀ x, good x = true → selected x = true) :
    ((l.filter good).map w).sum ≤ ((l.filter selected).map w).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hx : 0 ≤ w x := hw x (by simp)
      have hxs : ∀ y ∈ xs, 0 ≤ w y := by
        intro y hy
        exact hw y (by simp [hy])
      have hi := ih hxs
      by_cases hg : good x = true
      · have hs := himp x hg
        simp [hg, hs, hi]
      · by_cases hs : selected x = true
        · simp [hg, hs]
          linarith
        · simpa [hg, hs] using hi

private theorem goodP_le_accepted (weights : List (ℝ × ℝ))
    (estimates : List ℝ) (q δ ε : ℝ)
    (hlen : weights.length ≤ estimates.length)
    (hsep : 2 * ε < δ)
    (hw : ∀ w ∈ weights, 0 ≤ w.1) :
    goodPWeight weights estimates q ε ≤
      pmass (acceptedWeights weights estimates (q + δ / 2)) := by
  have hzip (x : (ℝ × ℝ) × ℝ)
      (hx : x ∈ weights.zip estimates) : 0 ≤ x.1.1 := by
    have hx' : x.1 ∈ (weights.zip estimates).map Prod.fst :=
      List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [List.map_fst_zip hlen] at hx'
    exact hw x.1 hx'
  have himp (x : (ℝ × ℝ) × ℝ)
      (hx : decide (|x.2 - q| ≤ ε) = true) :
      accepts (q + δ / 2) x = true := by
    have hgood : |x.2 - q| ≤ ε := of_decide_eq_true hx
    have hupper := (abs_le.mp hgood).2
    simp only [accepts, decide_eq_true_eq]
    linarith
  unfold goodPWeight pmass acceptedWeights
  simp only [List.map_map, Function.comp_def]
  exact filter_weight_le (weights.zip estimates)
    (fun x => x.1.1) (fun x => decide (|x.2 - q| ≤ ε))
    (accepts (q + δ / 2)) hzip himp

private theorem goodQ_le_rejected (weights : List (ℝ × ℝ))
    (estimates : List ℝ) (q δ ε : ℝ)
    (hlen : weights.length ≤ estimates.length)
    (hsep : 2 * ε < δ)
    (hw : ∀ w ∈ weights, 0 ≤ w.2) :
    goodQWeight weights estimates q δ ε ≤
      qmass (rejectedWeights weights estimates (q + δ / 2)) := by
  have hzip (x : (ℝ × ℝ) × ℝ)
      (hx : x ∈ weights.zip estimates) : 0 ≤ x.1.2 := by
    have hx' : x.1 ∈ (weights.zip estimates).map Prod.fst :=
      List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [List.map_fst_zip hlen] at hx'
    exact hw x.1 hx'
  have himp (x : (ℝ × ℝ) × ℝ)
      (hx : decide (|x.2 - (q + δ)| ≤ ε) = true) :
      (!(accepts (q + δ / 2) x)) = true := by
    have hgood : |x.2 - (q + δ)| ≤ ε := of_decide_eq_true hx
    have hlower := (abs_le.mp hgood).1
    have hge : q + δ / 2 ≤ x.2 := by linarith
    have hnot : ¬ x.2 < q + δ / 2 := not_lt.mpr hge
    simp [accepts, hnot]
  unfold goodQWeight qmass rejectedWeights
  simp only [List.map_map, Function.comp_def]
  exact filter_weight_le (weights.zip estimates)
    (fun x => x.1.2) (fun x => decide (|x.2 - (q + δ)| ≤ ε))
    (fun x => !(accepts (q + δ / 2) x)) hzip himp

/-- Successful estimates at the two separated prices induce the desired
per-seed binary test probabilities on the same finite observation paths. -/
theorem estimator_partition_success {n : ℕ} (tree : PositivePolicyTree n)
    (q δ ε : ℝ) (estimates : List ℝ)
    (hq : 0 < q) (hδ : 0 < δ) (hsep : 2 * ε < δ)
    (hlen : (pairedWeights tree q δ).length ≤ estimates.length) :
    let weights := pairedWeights tree q δ
    let accept := acceptedWeights weights estimates (q + δ / 2)
    goodPWeight weights estimates q ε ≤ pmass accept ∧
      qmass accept ≤ 1 - goodQWeight weights estimates q δ ε := by
  dsimp
  let weights := pairedWeights tree q δ
  let accept := acceptedWeights weights estimates (q + δ / 2)
  let reject := rejectedWeights weights estimates (q + δ / 2)
  have hpos := pairedWeights_pos tree q δ hq hδ
  have hperm : (accept ++ reject).Perm weights :=
    accepted_rejected_perm weights estimates (q + δ / 2) hlen
  have hP : goodPWeight weights estimates q ε ≤ pmass accept :=
    goodP_le_accepted weights estimates q δ ε hlen hsep
      (fun w hw => (hpos w hw).1.le)
  have hQgood : goodQWeight weights estimates q δ ε ≤ qmass reject :=
    goodQ_le_rejected weights estimates q δ ε hlen hsep
      (fun w hw => (hpos w hw).2.le)
  have hQsum : qmass accept + qmass reject = 1 := by
    rw [← qmass_append, qmass_perm hperm]
    exact pairedWeights_massQ tree q δ
  constructor
  · exact hP
  · linarith

/-- Uniform fixed-confidence success of a seed-dependent finite-path
estimator implies the adaptive test lower bound. The output list gives one
estimate for every Boolean observation path under the realized seed. -/
theorem randomized_seed_estimator_sample_lower {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (tree : Ω → PositivePolicyTree n)
    (q δ ε : ℝ) (estimates : Ω → List ℝ)
    (hq : 0 < q) (hδ : 0 < δ) (hδq : δ ≤ q / 2)
    (hsep : 2 * ε < δ)
    (hlen : ∀ ω, (pairedWeights (tree ω) q δ).length ≤
      (estimates ω).length)
    (hIntKL : Integrable (fun ω =>
      pathKL (pairedWeights (tree ω) q δ)) ρ)
    (hIntP : Integrable (fun ω => pmass
      (acceptedWeights (pairedWeights (tree ω) q δ) (estimates ω)
        (q + δ / 2))) ρ)
    (hIntQ : Integrable (fun ω => qmass
      (acceptedWeights (pairedWeights (tree ω) q δ) (estimates ω)
        (q + δ / 2))) ρ)
    (hIntGoodP : Integrable (fun ω => goodPWeight
      (pairedWeights (tree ω) q δ) (estimates ω) q ε) ρ)
    (hIntGoodQ : Integrable (fun ω => goodQWeight
      (pairedWeights (tree ω) q δ) (estimates ω) q δ ε) ρ)
    (hSuccP : (3 / 4 : ℝ) ≤ ∫ ω, goodPWeight
      (pairedWeights (tree ω) q δ) (estimates ω) q ε ∂ρ)
    (hSuccQ : (3 / 4 : ℝ) ≤ ∫ ω, goodQWeight
      (pairedWeights (tree ω) q δ) (estimates ω) q δ ε ∂ρ) :
    q ^ 2 / (2 * Real.sqrt 6 * δ ^ 2) ≤ (n : ℝ) := by
  let weights : Ω → List (ℝ × ℝ) := fun ω => pairedWeights (tree ω) q δ
  let accept : Ω → List (ℝ × ℝ) := fun ω =>
    acceptedWeights (weights ω) (estimates ω) (q + δ / 2)
  let reject : Ω → List (ℝ × ℝ) := fun ω =>
    rejectedWeights (weights ω) (estimates ω) (q + δ / 2)
  have hperm (ω : Ω) : (accept ω ++ reject ω).Perm
      (pairedWeights (tree ω) q δ) :=
    accepted_rejected_perm (weights ω) (estimates ω) (q + δ / 2)
      (hlen ω)
  have hpointP (ω : Ω) :
      goodPWeight (weights ω) (estimates ω) q ε ≤ pmass (accept ω) :=
    (estimator_partition_success (tree ω) q δ ε (estimates ω)
      hq hδ hsep (hlen ω)).1
  have hpointQ (ω : Ω) : qmass (accept ω) ≤
      1 - goodQWeight (weights ω) (estimates ω) q δ ε :=
    (estimator_partition_success (tree ω) q δ ε (estimates ω)
      hq hδ hsep (hlen ω)).2
  have hPint := integral_mono hIntGoodP hIntP hpointP
  have hP : (3 / 4 : ℝ) ≤ ∫ ω, pmass (accept ω) ∂ρ := by
    exact hSuccP.trans hPint
  have hIntOneMinus : Integrable (fun ω =>
      1 - goodQWeight (weights ω) (estimates ω) q δ ε) ρ :=
    (integrable_const _).sub hIntGoodQ
  have hQint := integral_mono hIntQ hIntOneMinus hpointQ
  have hQ : (∫ ω, qmass (accept ω) ∂ρ) ≤ (1 / 4 : ℝ) := by
    have hEq : (∫ ω, 1 - goodQWeight (weights ω)
        (estimates ω) q δ ε ∂ρ) =
        1 - (∫ ω, goodQWeight (weights ω)
          (estimates ω) q δ ε ∂ρ) := by
      rw [integral_sub (integrable_const (1 : ℝ)) hIntGoodQ]
      simp [weights]
    rw [hEq] at hQint
    linarith
  exact randomized_seed_test_sample_lower ρ tree q δ accept reject
    hq hδ hδq hperm hIntKL hIntP hIntQ hP hQ

/-- The fixed-confidence corollary's exact constant, now for arbitrary
continuously distributed hypothesis-independent policy randomization and a
seed-dependent finite-path estimator. -/
theorem randomized_seed_fixed_confidence_lower {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (tree : Ω → PositivePolicyTree n)
    (Q ε : ℝ) (estimates : Ω → List ℝ)
    (hQ : 0 < Q) (hε : 0 < ε) (hεQ : ε ≤ Q / 12)
    (hlen : ∀ ω, (pairedWeights (tree ω) (Q / 2) (3 * ε)).length ≤
      (estimates ω).length)
    (hIntKL : Integrable (fun ω =>
      pathKL (pairedWeights (tree ω) (Q / 2) (3 * ε))) ρ)
    (hIntP : Integrable (fun ω => pmass
      (acceptedWeights (pairedWeights (tree ω) (Q / 2) (3 * ε))
        (estimates ω) (Q / 2 + 3 * ε / 2))) ρ)
    (hIntQ : Integrable (fun ω => qmass
      (acceptedWeights (pairedWeights (tree ω) (Q / 2) (3 * ε))
        (estimates ω) (Q / 2 + 3 * ε / 2))) ρ)
    (hIntGoodP : Integrable (fun ω => goodPWeight
      (pairedWeights (tree ω) (Q / 2) (3 * ε))
        (estimates ω) (Q / 2) ε) ρ)
    (hIntGoodQ : Integrable (fun ω => goodQWeight
      (pairedWeights (tree ω) (Q / 2) (3 * ε))
        (estimates ω) (Q / 2) (3 * ε) ε) ρ)
    (hSuccP : (3 / 4 : ℝ) ≤ ∫ ω, goodPWeight
      (pairedWeights (tree ω) (Q / 2) (3 * ε))
        (estimates ω) (Q / 2) ε ∂ρ)
    (hSuccQ : (3 / 4 : ℝ) ≤ ∫ ω, goodQWeight
      (pairedWeights (tree ω) (Q / 2) (3 * ε))
        (estimates ω) (Q / 2) (3 * ε) ε ∂ρ) :
    Q ^ 2 / (72 * Real.sqrt 6 * ε ^ 2) ≤ (n : ℝ) := by
  have hbase := randomized_seed_estimator_sample_lower ρ tree
    (Q / 2) (3 * ε) ε estimates
    (by linarith) (by positivity) (by linarith)
    (by linarith) hlen hIntKL hIntP hIntQ hIntGoodP hIntGoodQ
    hSuccP hSuccQ
  have hs : Real.sqrt 6 ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have he : ε ≠ 0 := ne_of_gt hε
  have heq : (Q / 2) ^ 2 /
      (2 * Real.sqrt 6 * (3 * ε) ^ 2) =
      Q ^ 2 / (72 * Real.sqrt 6 * ε ^ 2) := by
    field_simp
    ring
  rw [heq] at hbase
  exact hbase

private theorem goodPWeight_nonneg {n : ℕ} (tree : PositivePolicyTree n)
    (q δ ε : ℝ) (estimates : List ℝ)
    (hq : 0 < q) (hδ : 0 < δ)
    (hlen : (pairedWeights tree q δ).length ≤ estimates.length) :
    0 ≤ goodPWeight (pairedWeights tree q δ) estimates q ε := by
  let weights := pairedWeights tree q δ
  let selected := ((weights.zip estimates).filter
    (fun x => decide (|x.2 - q| ≤ ε))).map Prod.fst
  have hpos : ∀ w ∈ selected, 0 < w.1 ∧ 0 < w.2 := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    have hx' : x ∈ weights.zip estimates := List.mem_of_mem_filter hx
    have hmem : x.1 ∈ weights := by
      have hm : x.1 ∈ (weights.zip estimates).map Prod.fst :=
        List.mem_map.mpr ⟨x, hx', rfl⟩
      rw [List.map_fst_zip hlen] at hm
      exact hm
    exact pairedWeights_pos tree q δ hq hδ x.1 hmem
  simpa [goodPWeight, pmass, selected, List.map_map, Function.comp_def,
    weights] using pmass_nonneg selected hpos

private theorem goodQWeight_nonneg {n : ℕ} (tree : PositivePolicyTree n)
    (q δ ε : ℝ) (estimates : List ℝ)
    (hq : 0 < q) (hδ : 0 < δ)
    (hlen : (pairedWeights tree q δ).length ≤ estimates.length) :
    0 ≤ goodQWeight (pairedWeights tree q δ) estimates q δ ε := by
  let weights := pairedWeights tree q δ
  let selected := ((weights.zip estimates).filter
    (fun x => decide (|x.2 - (q + δ)| ≤ ε))).map Prod.fst
  have hpos : ∀ w ∈ selected, 0 < w.1 ∧ 0 < w.2 := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    have hx' : x ∈ weights.zip estimates := List.mem_of_mem_filter hx
    have hmem : x.1 ∈ weights := by
      have hm : x.1 ∈ (weights.zip estimates).map Prod.fst :=
        List.mem_map.mpr ⟨x, hx', rfl⟩
      rw [List.map_fst_zip hlen] at hm
      exact hm
    exact pairedWeights_pos tree q δ hq hδ x.1 hmem
  simpa [goodQWeight, qmass, selected, List.map_map, Function.comp_def,
    weights] using qmass_nonneg selected hpos

/-- Measurability of the finite-path test and success probabilities gives
all integrability needed for the randomized estimator lower bound. -/
theorem randomized_seed_estimator_sample_lower_measurable
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (tree : Ω → PositivePolicyTree n)
    (q δ ε : ℝ) (estimates : Ω → List ℝ)
    (hq : 0 < q) (hδ : 0 < δ) (hδq : δ ≤ q / 2)
    (hsep : 2 * ε < δ)
    (hlen : ∀ ω, (pairedWeights (tree ω) q δ).length ≤
      (estimates ω).length)
    (hMeasKL : Measurable (fun ω =>
      pathKL (pairedWeights (tree ω) q δ)))
    (hMeasP : Measurable (fun ω => pmass
      (acceptedWeights (pairedWeights (tree ω) q δ) (estimates ω)
        (q + δ / 2))))
    (hMeasQ : Measurable (fun ω => qmass
      (acceptedWeights (pairedWeights (tree ω) q δ) (estimates ω)
        (q + δ / 2))))
    (hMeasGoodP : Measurable (fun ω => goodPWeight
      (pairedWeights (tree ω) q δ) (estimates ω) q ε))
    (hMeasGoodQ : Measurable (fun ω => goodQWeight
      (pairedWeights (tree ω) q δ) (estimates ω) q δ ε))
    (hSuccP : (3 / 4 : ℝ) ≤ ∫ ω, goodPWeight
      (pairedWeights (tree ω) q δ) (estimates ω) q ε ∂ρ)
    (hSuccQ : (3 / 4 : ℝ) ≤ ∫ ω, goodQWeight
      (pairedWeights (tree ω) q δ) (estimates ω) q δ ε ∂ρ) :
    q ^ 2 / (2 * Real.sqrt 6 * δ ^ 2) ≤ (n : ℝ) := by
  let accept : Ω → List (ℝ × ℝ) := fun ω =>
    acceptedWeights (pairedWeights (tree ω) q δ) (estimates ω)
      (q + δ / 2)
  let reject : Ω → List (ℝ × ℝ) := fun ω =>
    rejectedWeights (pairedWeights (tree ω) q δ) (estimates ω)
      (q + δ / 2)
  have hbounds (ω : Ω) :
      0 ≤ pmass (accept ω) ∧ pmass (accept ω) ≤ 1 ∧
      0 ≤ qmass (accept ω) ∧ qmass (accept ω) ≤ 1 :=
    test_mass_bounds (tree ω) q δ (accept ω) (reject ω)
      hq hδ (accepted_rejected_perm _ _ _ (hlen ω))
  have hIntKL : Integrable (fun ω =>
      pathKL (pairedWeights (tree ω) q δ)) ρ := by
    apply integrable_of_measurable_bounds ρ _ _ hMeasKL
    · intro ω
      exact pathKL_nonneg' (tree ω) q δ hq hδ
    · intro ω
      exact adaptive_tree_KL_upper (tree ω) q δ hq hδ hδq
  have hIntP : Integrable (fun ω => pmass (accept ω)) ρ := by
    apply integrable_of_measurable_bounds ρ _ 1 hMeasP
    · exact fun ω => (hbounds ω).1
    · exact fun ω => (hbounds ω).2.1
  have hIntQ : Integrable (fun ω => qmass (accept ω)) ρ := by
    apply integrable_of_measurable_bounds ρ _ 1 hMeasQ
    · exact fun ω => (hbounds ω).2.2.1
    · exact fun ω => (hbounds ω).2.2.2
  have hIntGoodP : Integrable (fun ω => goodPWeight
      (pairedWeights (tree ω) q δ) (estimates ω) q ε) ρ := by
    apply integrable_of_measurable_bounds ρ _ 1 hMeasGoodP
    · intro ω
      exact goodPWeight_nonneg (tree ω) q δ ε (estimates ω)
        hq hδ (hlen ω)
    · intro ω
      exact (estimator_partition_success (tree ω) q δ ε
        (estimates ω) hq hδ hsep (hlen ω)).1.trans
        (hbounds ω).2.1
  have hIntGoodQ : Integrable (fun ω => goodQWeight
      (pairedWeights (tree ω) q δ) (estimates ω) q δ ε) ρ := by
    apply integrable_of_measurable_bounds ρ _ 1 hMeasGoodQ
    · intro ω
      exact goodQWeight_nonneg (tree ω) q δ ε (estimates ω)
        hq hδ (hlen ω)
    · intro ω
      have h := (estimator_partition_success (tree ω) q δ ε
        (estimates ω) hq hδ hsep (hlen ω)).2
      have hnonneg := (hbounds ω).2.2.1
      linarith
  exact randomized_seed_estimator_sample_lower ρ tree q δ ε estimates
    hq hδ hδq hsep hlen hIntKL hIntP hIntQ hIntGoodP hIntGoodQ
    hSuccP hSuccQ

end IndirectMultipliers.AdaptiveBinary
