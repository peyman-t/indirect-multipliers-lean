import IndirectMultipliers.SharpMarkKL
import IndirectMultipliers.AdaptiveKernelPath

/-! Theorem 12 for arbitrary hypothesis-independent policy and test randomness.
A single random seed selects the entire contingent policy and its decision rule.
The measurable probabilities of accepting q suffice. No measurability of the
individual path KL as a function of the seed is required for this proof. -/

namespace IndirectMultipliers.AdaptiveBinary

open Real MeasureTheory

private theorem list_mass_nonneg (l : List (ℝ × ℝ))
    (h : ∀ w ∈ l, 0 < w.1 ∧ 0 < w.2) : 0 ≤ pmass l ∧ 0 ≤ qmass l := by
  induction l with
  | nil => simp [pmass, qmass]
  | cons w l ih =>
    have hw := h w (by simp)
    obtain ⟨hp, hq⟩ := ih (fun v hv => h v (List.mem_cons_of_mem w hv))
    exact ⟨add_nonneg hw.1.le hp, add_nonneg hw.2.le hq⟩

private theorem partition_bounds {n : ℕ} (tree : PositivePolicyTree n)
    (q δ : ℝ) (a b : List (ℝ × ℝ)) (hq : 0 < q) (hδ : 0 < δ)
    (hperm : (a ++ b).Perm (pairedWeights tree q δ)) :
    pmass a ∈ Set.Icc (0 : ℝ) 1 ∧ qmass a ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos := pairedWeights_pos tree q δ hq hδ
  have ha := list_mass_nonneg a (fun w hw =>
    hpos w (hperm.mem_iff.mp (List.mem_append.mpr (Or.inl hw))))
  have hb := list_mass_nonneg b (fun w hw =>
    hpos w (hperm.mem_iff.mp (List.mem_append.mpr (Or.inr hw))))
  have hP := (hperm.map Prod.fst).sum_eq.trans (pairedWeights_massP tree q δ)
  have hQ := (hperm.map Prod.snd).sum_eq.trans (pairedWeights_massQ tree q δ)
  rw [List.map_append, List.sum_append] at hP hQ
  change pmass a + pmass b = 1 at hP
  change qmass a + qmass b = 1 at hQ
  exact ⟨⟨ha.1, (le_add_of_nonneg_right hb.1).trans_eq hP⟩,
    ⟨ha.2, (le_add_of_nonneg_right hb.2).trans_eq hQ⟩⟩

private theorem seed_integrable {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) : Integrable f ρ := by
  refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]
    exact (hb ω).2

/-- The exact binary decision lower bound and the linear information ceiling for
any random mixture of history-dependent policies and test partitions. -/
theorem randomized_seed_test_exponential {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (tree : Ω → PositivePolicyTree n)
    (q δ : ℝ) (accept reject : Ω → List (ℝ × ℝ))
    (hq : 0 < q) (hδ : 0 < δ)
    (hperm : ∀ ω, (accept ω ++ reject ω).Perm (pairedWeights (tree ω) q δ))
    (hMeasP : Measurable (fun ω => pmass (accept ω)))
    (hMeasQ : Measurable (fun ω => qmass (accept ω)))
    (hP : (3 / 4 : ℝ) ≤ ∫ ω, pmass (accept ω) ∂ρ)
    (hQ : (∫ ω, qmass (accept ω) ∂ρ) ≤ (1 / 4 : ℝ)) :
    log 3 / 2 ≤ (n : ℝ) * (δ / q - log (1 + δ / q)) := by
  have hbd (ω : Ω) := partition_bounds (tree ω) q δ (accept ω) (reject ω) hq hδ (hperm ω)
  have hp := seed_integrable ρ hMeasP (fun ω => (hbd ω).1)
  have hr := seed_integrable ρ hMeasQ (fun ω => (hbd ω).2)
  have hpoint (ω : Ω) :
      pmass (accept ω) * log 9 - log 3 - (8 / 3 : ℝ) * (qmass (accept ω) - 1 / 4) ≤
        (n : ℝ) * (δ / q - log (1 + δ / q)) :=
    (tree_test_linear_KL_lower (tree ω) q δ (accept ω) (reject ω) hq hδ (hperm ω)).trans
      (adaptive_tree_KL_exponential (tree ω) q δ hq hδ)
  have h1 := hp.mul_const (log 9)
  have h2 : Integrable (fun ω => qmass (accept ω) - 1 / 4) ρ := hr.sub (integrable_const (1 / 4 : ℝ))
  have h3 : Integrable (fun ω => pmass (accept ω) * log 9 - log 3) ρ := h1.sub (integrable_const (log 3))
  have h4 := h2.const_mul (8 / 3 : ℝ)
  have h := integral_mono (h3.sub h4) (integrable_const _) hpoint
  simp only [Pi.sub_apply] at h
  rw [integral_sub h3 h4, integral_sub h1 (integrable_const _),
    integral_mul_const, integral_const_mul, integral_sub hr (integrable_const _)] at h
  simp [measureReal_def] at h
  have h9 : log 9 = 2 * log 3 := by
    rw [show (9 : ℝ) = 3 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
    ring
  have hpos : 0 ≤ log 3 := log_nonneg (by norm_num)
  have hn := mul_le_mul_of_nonneg_right hP hpos
  rw [h9] at h
  linarith only [hn, hQ, h]

/-- Theorem 12. The receiver uses a hypothesis-independent random seed both
to choose a positive scale at each history and to select its terminal test.
Both error probabilities are bounded by 1/4 after averaging over that seed. -/
theorem seeded_history_test_sharp {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (β : Ω → List Bool → ℝ) (hβ : ∀ ω history, 0 < β ω history)
    (q δ : ℝ) (accept reject : Ω → List (ℝ × ℝ))
    (hq : 0 < q) (hδ : 0 < δ)
    (hperm : ∀ ω, (accept ω ++ reject ω).Perm
      (pairedWeights (treeFromSeed β hβ n ω []) q δ))
    (hMeasP : Measurable (fun ω => pmass (accept ω)))
    (hMeasQ : Measurable (fun ω => qmass (accept ω)))
    (hP : (3 / 4 : ℝ) ≤ ∫ ω, pmass (accept ω) ∂ρ)
    (hQ : (∫ ω, qmass (accept ω) ∂ρ) ≤ (1 / 4 : ℝ)) :
    log 3 * (q / δ) ^ 2 ≤ (n : ℝ) :=
  sample_count_from_exponential hq hδ
    (randomized_seed_test_exponential ρ (fun ω => treeFromSeed β hβ n ω [])
      q δ accept reject hq hδ hperm hMeasP hMeasQ hP hQ)

/-- Uniform estimator success at two separated prices implies a successful
test, via the midpoint rule. Integrability of the two success probabilities
also follows from their positive lower bounds on the integrals. -/
theorem randomized_seed_estimator_sharp {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (tree : Ω → PositivePolicyTree n)
    (q δ ε : ℝ) (estimates : Ω → List ℝ)
    (hq : 0 < q) (hδ : 0 < δ) (hsep : 2 * ε < δ)
    (hlen : ∀ ω, (pairedWeights (tree ω) q δ).length ≤ (estimates ω).length)
    (hMeasP : Measurable (fun ω => pmass
      (acceptedWeights (pairedWeights (tree ω) q δ) (estimates ω) (q + δ / 2))))
    (hMeasQ : Measurable (fun ω => qmass
      (acceptedWeights (pairedWeights (tree ω) q δ) (estimates ω) (q + δ / 2))))
    (hSuccP : (3 / 4 : ℝ) ≤ ∫ ω, goodPWeight
      (pairedWeights (tree ω) q δ) (estimates ω) q ε ∂ρ)
    (hSuccQ : (3 / 4 : ℝ) ≤ ∫ ω, goodQWeight
      (pairedWeights (tree ω) q δ) (estimates ω) q δ ε ∂ρ) :
    log 3 * (q / δ) ^ 2 ≤ (n : ℝ) := by
  let weights := fun ω => pairedWeights (tree ω) q δ
  let accept := fun ω => acceptedWeights (weights ω) (estimates ω) (q + δ / 2)
  let reject := fun ω => rejectedWeights (weights ω) (estimates ω) (q + δ / 2)
  have hperm (ω : Ω) : (accept ω ++ reject ω).Perm (weights ω) := by
    unfold accept reject acceptedWeights rejectedWeights
    rw [← List.map_append]
    have hp := (List.filter_append_perm (accepts (q + δ / 2))
      ((weights ω).zip (estimates ω))).map Prod.fst
    simpa [List.map_fst_zip (show (weights ω).length ≤ (estimates ω).length from hlen ω)]
      using hp
  have hbd (ω : Ω) := partition_bounds (tree ω) q δ (accept ω) (reject ω) hq hδ (hperm ω)
  have hp := seed_integrable ρ hMeasP (fun ω => (hbd ω).1)
  have hr := seed_integrable ρ hMeasQ (fun ω => (hbd ω).2)
  have hp' : Integrable (fun ω => goodPWeight (weights ω) (estimates ω) q ε) ρ := by
    by_contra hn
    have hzero := integral_undef hn
    change (3 / 4 : ℝ) ≤ ∫ ω, goodPWeight (weights ω) (estimates ω) q ε ∂ρ at hSuccP
    rw [hzero] at hSuccP
    norm_num at hSuccP
  have hr' : Integrable (fun ω => goodQWeight (weights ω) (estimates ω) q δ ε) ρ := by
    by_contra hn
    have hzero := integral_undef hn
    change (3 / 4 : ℝ) ≤ ∫ ω, goodQWeight (weights ω) (estimates ω) q δ ε ∂ρ at hSuccQ
    rw [hzero] at hSuccQ
    norm_num at hSuccQ
  have hpoint (ω : Ω) := estimator_partition_success (tree ω) q δ ε
    (estimates ω) hq hδ hsep (hlen ω)
  refine sample_count_from_exponential hq hδ (randomized_seed_test_exponential ρ tree
    q δ accept reject hq hδ hperm hMeasP hMeasQ ?_ ?_)
  · exact hSuccP.trans (integral_mono hp' hp (fun ω => (hpoint ω).1))
  · have hc := integral_mono hr ((integrable_const (1 : ℝ)).sub hr') (fun ω => (hpoint ω).2)
    simp only [Pi.sub_apply] at hc
    rw [integral_sub (integrable_const _) hr'] at hc
    simp [measureReal_def, weights, accept] at hc ⊢
    linarith only [hc, hSuccQ]

/-- Corollary 13 for arbitrary history-indexed positive-scale kernels. The two
tested prices Q/2 and Q/2+3ε lie in [0,Q] for every 0<ε≤Q/6. -/
theorem history_scale_kernel_confidence_sharp {n : ℕ}
    (κ : ScaleNode n → Measure (Set.Ioi (0 : ℝ)))
    [∀ i, IsProbabilityMeasure (κ i)] (Q ε : ℝ)
    (estimate : (ScaleNode n → Set.Ioi (0 : ℝ)) → List Bool → ℝ)
    (hest : ∀ v, Measurable (fun ω => estimate ω v))
    (hε : 0 < ε) (hεQ : ε ≤ Q / 6)
    (hSuccP : (3 / 4 : ℝ) ≤ ∫ ω, goodPWeight
       (pairedWeights (treeFromScaleSeed ω) (Q / 2) (3 * ε))
       (estimatesFromPaths estimate ω) (Q / 2) ε ∂scaleSeedLaw κ)
    (hSuccQ : (3 / 4 : ℝ) ≤ ∫ ω, goodQWeight
       (pairedWeights (treeFromScaleSeed ω) (Q / 2) (3 * ε))
       (estimatesFromPaths estimate ω) (Q / 2) (3 * ε) ε ∂scaleSeedLaw κ) :
    log 3 * Q ^ 2 / (36 * ε ^ 2) ≤ (n : ℝ) := by
  letI : IsProbabilityMeasure (scaleSeedLaw κ) := scaleSeedLaw_isProbabilityMeasure κ
  have hlen (ω : ScaleNode n → Set.Ioi (0 : ℝ)) :
      (pairedWeights (treeFromScaleSeed ω) (Q / 2) (3 * ε)).length ≤
        (estimatesFromPaths estimate ω).length := by
    rw [pairedWeights_eq_binaryPaths_map]
    simp [estimatesFromPaths]
  have hmeas := accepted_mass_measurable (Q / 2) (3 * ε)
    (Q / 2 + 3 * ε / 2) estimate hest
  have h := randomized_seed_estimator_sharp (scaleSeedLaw κ) treeFromScaleSeed
    (Q / 2) (3 * ε) ε (estimatesFromPaths estimate)
    (by linarith) (by linarith) (by linarith) hlen
    hmeas.1 hmeas.2 hSuccP hSuccQ
  exact le_trans (by apply le_of_eq; field_simp; ring_nf; simp) h

end IndirectMultipliers.AdaptiveBinary
