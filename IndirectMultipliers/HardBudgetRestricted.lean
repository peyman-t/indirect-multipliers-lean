import IndirectMultipliers.HardBudgetExpectation
import IndirectMultipliers.SaddleDirectional
import IndirectMultipliers.RestrictedGapContinuousOn

/-! Explicit restricted saddle gap at a measurable, data-dependent prefix
and deterministic lower/upper prefix lengths from capped per-coordinate cost. -/

namespace IndirectMultipliers.HardBudget

open MeasureTheory
open IndirectMultipliers.ProjectedRegret
open IndirectMultipliers.StochasticGap
open IndirectMultipliers.ConvergenceAssembly
open IndirectMultipliers.SaddleJensen
open IndirectMultipliers.RestrictedGapContinuousOn

noncomputable section

/-- Completed vectors at a budget m of scalar probes. The next vector can
be virtual, including any part of it that would exhaust the budget. -/
theorem completed_vectors {m d K N : ℕ} (c : ℕ → ℕ) (hd : 0 < d) (hK : 0 < K)
    (hmin : ∀ t, d ≤ c t) (hmax : ∀ t, c t ≤ K*d)
    (hused : ∑ t ∈ Finset.range N, c t ≤ m)
    (hnext : m < ∑ t ∈ Finset.range (N+1), c t) :
    m / (K*d) ≤ N ∧ N ≤ m / d := by
  constructor
  · have hbound : (∑ t ∈ Finset.range (N+1), c t) ≤ (N+1)*(K*d) := by
      simpa using Finset.sum_le_sum (s := Finset.range (N+1)) (fun t _ => hmax t)
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.mul_pos hK hd)).2
      (hnext.trans_le hbound))
  · have hbound : N*d ≤ ∑ t ∈ Finset.range N, c t := by
      simpa using Finset.sum_le_sum (s := Finset.range N) (fun t _ => hmin t)
    exact (Nat.le_div_iff_mul_le hd).2 (hbound.trans hused)

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {p q d : ℕ}

/-- Measurable selection of the prefix, with no filtration condition. -/
private theorem measurable_prefix (N : Ω → ℕ) (hN : Measurable N)
    (g : ℕ → Ω → ℝ) (hg : ∀ n, Measurable (g n)) :
    Measurable (fun ω => g (N ω) ω) := by
  intro S hS
  have heq : (fun ω => g (N ω) ω) ⁻¹' S =
      ⋃ n, (N ⁻¹' {n}) ∩ (g n ⁻¹' S) := by
    ext ω
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨N ω, rfl, h⟩
    · intro h
      rcases Set.mem_iUnion.mp h with ⟨n, hn, hω⟩
      have h' : N ω = n := hn
      change g (N ω) ω ∈ S
      rw [h']
      exact hω
  rw [heq]
  exact MeasurableSet.iUnion (fun n => (hN (measurableSet_singleton n)).inter (hg n hS))

/-- A reported prefix in [L,U] can be chosen using the entire trajectory.
All oracle assumptions apply to the virtual process, before selecting N. -/
theorem hard_budget_restricted_gap
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L U : ℕ} (hL : 0 < L)
    (N : Ω → ℕ) (hN : Measurable N) (hl : ∀ ω, L ≤ N ω) (hu : ∀ ω, N ω ≤ U)
    (X : Set (Fin p → ℝ)) (Λ : Set (Fin q → ℝ))
    (f : (Fin p → ℝ) → (Fin q → ℝ) → ℝ)
    (hX : X.Nonempty) (hΛ : Λ.Nonempty)
    (hXc : IsCompact X) (hΛc : IsCompact Λ)
    (hf : ContinuousOn (fun a : (Fin p → ℝ) × (Fin q → ℝ) => f a.1 a.2)
      (X ×ˢ Λ))
    (hconc : ∀ v ∈ Λ, ConcaveOn ℝ X (fun y => f y v))
    (hconv : ∀ u ∈ X, ConvexOn ℝ Λ (fun v => f u v))
    (x : ℕ → Ω → Fin p → ℝ) (lam : ℕ → Ω → Fin q → ℝ)
    (hx : ∀ t ω, x t ω ∈ X) (hlam : ∀ t ω, lam t ω ∈ Λ)
    (hxmeas : ∀ t, Measurable (x t)) (hlammeas : ∀ t, Measurable (lam t))
    (encode : (Fin p → ℝ) → (Fin q → ℝ) → Fin d → ℝ)
    (Z : Set (Fin d → ℝ)) (hZ : Z = {w | ∃ u ∈ X, ∃ v ∈ Λ, w = encode u v})
    (P : (Fin d → ℝ) → Fin d → ℝ)
    (η D G V bias : ℝ) (hη : 0 < η) (hD : 0 < D) (hV : 0 < V)
    (hLU : L ≤ U)
    (z F Fhat b ξ : ℕ → Ω → Fin d → ℝ)
    (henc : ∀ t ω, z t ω = encode (x t ω) (lam t ω))
    (gx : ℕ → Ω → ((Fin p → ℝ) →L[ℝ] ℝ))
    (gLam : ℕ → Ω → ((Fin q → ℝ) →L[ℝ] ℝ))
    (hgx : ∀ t ω, HasFDerivAt (fun y => f y (lam t ω)) (gx t ω) (x t ω))
    (hgLam : ∀ t ω, HasFDerivAt (fun v => f (x t ω) v) (gLam t ω) (lam t ω))
    (hop : ∀ ω t u, u ∈ X → ∀ v, v ∈ Λ →
      gx t ω (u - x t ω) - gLam t ω (v - lam t ω) =
        dot (F t ω) (fun i => z t ω i - encode u v i))
    (hne : ∀ w c, sqDist (P w) (P c) ≤ sqDist w c)
    (hfix : ∀ u ∈ Z, P u = u) (hproj : ∀ w, P w ∈ Z)
    (hz : ∀ ω t, z (t+1) ω = P (fun i => z t ω i - η*Fhat t ω i))
    (horacle : ∀ ω t i, Fhat t ω i = F t ω i + b t ω i + ξ t ω i)
    (hb : ∀ ω t, Real.sqrt (sqNorm (b t ω)) ≤ bias)
    (hdiam : ∀ u ∈ Z, ∀ w ∈ Z, Real.sqrt (sqDist u w) ≤ D)
    (m : ℕ → MeasurableSpace Ω) (hm : ∀ t, m t ≤ m₀) (hmono : Monotone m)
    (hsigma : ∀ t, SigmaFinite (μ.trim (hm t)))
    (hzmeas : ∀ t, Measurable[m t] (z t))
    (hξ : ∀ t, Measurable[m (t+1)] (ξ t))
    (hint : ∀ t : Fin U, Integrable (fun ω => sqNorm (ξ t ω)) μ)
    (hzero : ∀ (t : Fin U) i, μ[(fun ω => ξ t ω i)|m t] =ᵐ[μ] 0)
    (hvar : ∀ t : Fin U, ∀ᵐ ω ∂μ, μ[(fun w => sqNorm (ξ t w))|m t] ω ≤ V)
    (hFint : ∀ t : Fin U, Integrable (fun ω => sqNorm (Fhat t ω)) μ)
    (hG : ∀ t : Fin U, ∀ᵐ ω ∂μ, μ[(fun w => sqNorm (Fhat t w))|m t] ω ≤ G^2) :
    (∫ ω, restrictedGap X Λ f
      (average (fun t : Fin (N ω) => x t ω))
      (average (fun t : Fin (N ω) => lam t ω)) ∂μ) ≤
      D*bias + (D^2/(2*η) + η*(U:ℝ)*G^2/2 + 2*D*Real.sqrt ((U:ℝ)*V)) / (L:ℝ) := by
  let g := fun (n : ℕ) (ω : Ω) => restrictedGap X Λ f
    (average (fun t : Fin n => x t ω)) (average (fun t : Fin n => lam t ω))
  obtain ⟨x₀,hx₀⟩ := hX
  obtain ⟨v₀,hv₀⟩ := hΛ
  let u₀ := encode x₀ v₀
  have hu₀ : u₀ ∈ Z := by rw [hZ]; exact ⟨x₀,hx₀,v₀,hv₀,rfl⟩
  have hXcv := (hconc v₀ hv₀).1
  have hΛcv := (hconv x₀ hx₀).1
  have hpos (ω : Ω) : 0 < N ω := hL.trans_le (hl ω)
  have hxmem (n : ℕ) (hn : 0 < n) (ω : Ω) :
      average (fun t : Fin n => x t ω) ∈ X :=
    average_mem_of_convex hn X hXcv _ (fun t => hx t ω)
  have hlmem (n : ℕ) (hn : 0 < n) (ω : Ω) :
      average (fun t : Fin n => lam t ω) ∈ Λ :=
    average_mem_of_convex hn Λ hΛcv _ (fun t => hlam t ω)
  have hg : ∀ n, Measurable (g n) := by
    intro n
    by_cases hn : 0 < n
    · exact restrictedGap_measurable_fin_average_of_continuousOn X Λ f hXc hΛc hf
        (fun t : Fin n => x t) (fun t => lam t) (fun t => hxmeas t)
        (fun t => hlammeas t) (hxmem n hn) (hlmem n hn)
    · have hn' : n = 0 := Nat.eq_zero_of_not_pos hn
      subst n
      simp [g, average]
  have hgi : Integrable (fun ω => g (N ω) ω) μ := by
    letI : CompactSpace X := isCompact_iff_compactSpace.mp hXc
    letI : CompactSpace Λ := isCompact_iff_compactSpace.mp hΛc
    obtain ⟨w, _, hw⟩ := (isCompact_univ : IsCompact (Set.univ : Set (X × Λ))).exists_isMaxOn
      ⟨(⟨x₀,hx₀⟩,⟨v₀,hv₀⟩), Set.mem_univ _⟩
      (restrictedGap_on_subtypes_continuous X Λ f hXc hΛc hf).norm.continuousOn
    apply Integrable.mono' (integrable_const ‖restrictedGap X Λ f w.1.1 w.2.1‖)
      (measurable_prefix N hN g hg).aestronglyMeasurable
    filter_upwards [] with ω
    exact hw (Set.mem_univ ((⟨_,hxmem _ (hpos ω) ω⟩, ⟨_,hlmem _ (hpos ω) ω⟩) : X × Λ))
  have hzmem (t : ℕ) (ω : Ω) : z t ω ∈ Z := by
    rw [hZ]
    exact ⟨x t ω,hx t ω,lam t ω,hlam t ω,henc t ω⟩
  have hU : 0 < U := hL.trans_le hLU
  let γ := D/Real.sqrt ((U:ℝ)*V)
  have hγ : 0 < γ := by unfold γ; positivity
  rw [← optimal_noise_coefficient D V hD hV hU, ← add_assoc]
  apply hard_budget_expected_gap μ hL N hl hu Z P u₀ hu₀ η D G V bias γ hη hγ hV.le
    z F Fhat b ξ hne hfix hproj hz hzmem horacle hb hdiam m hm hmono hsigma
    hzmeas hξ hint hzero hvar hFint hG (fun ω => g (N ω) ω) hgi
  intro ω
  let xb := average (fun t : Fin (N ω) => x t ω)
  let vb := average (fun t : Fin (N ω) => lam t ω)
  have hcx : ContinuousOn (fun u => f u vb) X := by
    have hm' : Set.MapsTo (fun u => (u,vb)) X (X ×ˢ Λ) :=
      fun _ hu => ⟨hu,hlmem _ (hpos ω) ω⟩
    exact hf.comp (continuous_id.prodMk continuous_const).continuousOn hm'
  have hcv : ContinuousOn (fun v => f xb v) Λ := by
    have hm' : Set.MapsTo (fun v => (xb,v)) Λ (X ×ˢ Λ) :=
      fun _ hv => ⟨hxmem _ (hpos ω) ω,hv⟩
    exact hf.comp (continuous_const.prodMk continuous_id).continuousOn hm'
  obtain ⟨um,hum,hmax⟩ := hXc.exists_isMaxOn ⟨x₀,hx₀⟩
    hcx
  obtain ⟨vm,hvm,hmin⟩ := hΛc.exists_isMinOn ⟨v₀,hv₀⟩
    hcv
  change restrictedGap X Λ f xb vb ≤ _
  rw [← pair_gap_eq_restricted_gap_of_extrema X Λ f xb vb um hum
    (fun _ hu => hmax hu) vm hvm (fun _ hv => hmin hv)]
  apply pair_gap_pathwise (hpos ω) X Λ f (fun t => x t) (fun t => lam t)
    encode Z hZ u₀ D (fun t => F t) (fun t => z t)
    (fun w hw => hdiam w hw u₀ hu₀) ⟨x₀,hx₀⟩ ⟨v₀,hv₀⟩
    (fun t => hx t) (fun t => hlam t) hconc hconv _ ω
  intro w t u hu v hv
  exact IndirectMultipliers.SaddleDirectional.saddle_first_order_dot_of_fderiv
    X Λ f hXcv hΛcv hconc hconv (x t w) u (hx t w) hu
    (lam t w) v (hlam t w) hv (gx t w) (gLam t w) (hgx t w) (hgLam t w)
    (F t w) (z t w) encode (hop w t u hu v hv)

end

end IndirectMultipliers.HardBudget
