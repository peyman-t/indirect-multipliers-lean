import IndirectMultipliers.ConvergenceAssembly
import IndirectMultipliers.ProjectionFiltration

/-!
A hard field allowance leaves a data-dependent number of completed updates.
All estimates below hold simultaneously for every prefix. Neither optional
stopping nor independence of the reported prefix length is required.
-/

namespace IndirectMultipliers.HardBudget

open MeasureTheory
open IndirectMultipliers.ProjectedRegret
open IndirectMultipliers.StochasticGap
open IndirectMultipliers.OracleBudget

noncomputable section

/-- Auxiliary scalar projection used only by the proof. -/
def clip (x : ℝ) : ℝ := max 0 (min x 1)

theorem clip_mem (x : ℝ) : clip x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private theorem clip_sq (x v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (clip x - v)^2 ≤ (x - v)^2 := by
  rcases hv with ⟨hv₀,hv₁⟩
  unfold clip
  by_cases h : x ≤ 0
  · rw [min_eq_left (h.trans zero_le_one), max_eq_left h]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hv₀]
  by_cases h' : x ≤ 1
  · rw [min_eq_left h', max_eq_right (le_of_not_ge h)]
  · rw [min_eq_right (le_of_not_ge h'), max_eq_right zero_le_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h')) (sub_nonneg.mpr hv₁)]

private theorem scalar_step (D γ x h v c : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hvar : h^2 ≤ D^2 * c) (hc : 0 ≤ c) :
    2*γ * ((v-x)*h) ≤ D^2*(x-v)^2 -
        D^2*(clip (x+γ*h/D^2)-v)^2 + γ^2*c := by
  by_cases hz : D = 0
  · subst D
    have hh : h = 0 := by nlinarith
    rw [hh]
    simpa using mul_nonneg (sq_nonneg γ) hc
  have h₁ := mul_le_mul_of_nonneg_left (clip_sq (x + γ*h/D^2) v hv) (sq_nonneg D)
  have h₂ := mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (sq_pos_of_ne_zero hz)).2 (by simpa [mul_comm] using hvar) :
      h^2/D^2 ≤ c) (sq_nonneg γ)
  have h₃ : D^2*(x+γ*h/D^2-v)^2 =
      D^2*(x-v)^2 + 2*γ*((x-v)*h) + γ^2*(h^2/D^2) := by
    field_simp
    ring
  linarith only [h₁,h₂,h₃]

/-- Compare with one up to N, then zero up to U. At the switch the new
squared distance is at most one, since all scalar iterates are in [0,1]. -/
theorem scalar_prefix (D γ : ℝ) (a H c : ℕ → ℝ)
    (hinit : a 0 = 1) (hstep : ∀ t, a (t+1) = clip (a t+γ*H t/D^2))
    (hvar : ∀ t, H t ^ 2 ≤ D^2 * c t) (hc : ∀ t, 0 ≤ c t)
    {N U : ℕ} (hNU : N ≤ U) :
    2*γ * ((∑ t ∈ Finset.range N, H t) - ∑ t ∈ Finset.range U, a t*H t)
      ≤ D^2 + γ^2 * ∑ t ∈ Finset.range U, c t := by
  have hcost (t : ℕ) (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
      2*γ * ((v-a t)*H t) ≤ D^2*(a t-v)^2 - D^2*(a (t+1)-v)^2 + γ^2*c t := by
    rw [hstep]
    exact scalar_step _ _ _ _ _ _ hv (hvar t) (hc t)
  have hfirst :
      2*γ * ((∑ t ∈ Finset.range N, H t) - ∑ t ∈ Finset.range N, a t*H t)
      ≤ γ^2 * ∑ t ∈ Finset.range N, c t := by
    have hh := Finset.sum_le_sum (s := Finset.range N)
      (fun t _ => hcost t 1 ⟨zero_le_one, le_rfl⟩)
    rw [Finset.sum_add_distrib,
        telescoping_distance (fun t => D^2*(a t-1)^2) N, hinit] at hh
    simp_rw [sub_mul, one_mul, ← Finset.mul_sum, Finset.sum_sub_distrib] at hh
    linarith [mul_nonneg (sq_nonneg D) (sq_nonneg (a N-1))]
  have hsecond :
      2*γ * ((∑ t ∈ Finset.range N, H t) - ∑ t ∈ Finset.range U, a t*H t)
       ≤ D^2 - D^2*(a U)^2 + γ^2 * ∑ t ∈ Finset.range U, c t := by
    induction U, hNU using Nat.le_induction with
    | base =>
      have hbound : a N ∈ Set.Icc (0 : ℝ) 1 := by
        cases N with
        | zero => rw [hinit]; exact ⟨zero_le_one, le_rfl⟩
        | succ n => rw [hstep]; exact clip_mem _
      have hh : (a N)^2 ≤ 1 := by nlinarith [hbound.1,hbound.2]
      linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg D)]
    | succ u _ ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [hcost u 0 ⟨le_rfl,zero_le_one⟩]
  linarith [mul_nonneg (sq_nonneg D) (sq_nonneg (a U))]

/-- Vector score of the two predictable iterates. -/
def score {d : ℕ} (x y z : Fin d → ℝ) : ℝ := dot x (fun i => y i-z i)

private theorem sum_sq_mono {N U d : ℕ} (hNU : N ≤ U) (x : ℕ → Fin d → ℝ) :
    (∑ t ∈ Finset.range N, sqNorm (x t)) ≤
    ∑ t ∈ Finset.range U, sqNorm (x t) :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNU)
    (fun _ _ _ => sqNorm_nonneg _)

/-- The vector comparator controls the choice of saddle comparator. The
scalar comparator controls the prefix. Only a predictable transform remains. -/
theorem noise_prefix {d N U : ℕ} (hNU : N ≤ U)
    (P : (Fin d → ℝ) → Fin d → ℝ) (u : Fin d → ℝ)
    (D γ : ℝ) (hγ : 0 < γ)
    (z y ξ : ℕ → Fin d → ℝ) (a : ℕ → ℝ)
    (hne : ∀ b c, sqDist (P b) (P c) ≤ sqDist b c)
    (hfix : P u = u) (hy : ∀ t, y (t+1) = P (fun i => y t i + γ*ξ t i))
    (hy₀ : sqDist (y 0) u ≤ D^2) (hd : ∀ t, sqDist (y t) (z t) ≤ D^2)
    (ha₀ : a 0 = 1) (ha : ∀ t, a (t+1) = clip (a t+γ*score (ξ t) (y t) (z t)/D^2)) :
    -(∑ t ∈ Finset.range N, score (ξ t) (z t) u) ≤
      (D^2+γ^2 * ∑ t ∈ Finset.range U, sqNorm (ξ t))/γ +
        ∑ t ∈ Finset.range U, a t * score (ξ t) (y t) (z t) := by
  let H := fun t => score (ξ t) (y t) (z t)
  have hvar (t : ℕ) : H t ^ 2 ≤ D^2 * sqNorm (ξ t) := by
    rw [mul_comm (D^2)]
    exact (dot_sq_le_sqNorm_mul_sqNorm _ _).trans
      (mul_le_mul_of_nonneg_left (hd t) (sqNorm_nonneg _))
  have hscalar := scalar_prefix D γ a H (fun t => sqNorm (ξ t)) ha₀ ha
    hvar (fun t => sqNorm_nonneg _) hNU
  have hvector := projected_cumulative_regret P y (fun t i => -ξ t i) u γ N
    hne (fun t => by simpa using hy t) hfix
  have hneg (t : ℕ) :
      dot (fun i => -ξ t i) (fun i => y t i-u i) =
      -score (ξ t) (z t) u - H t := by
    unfold H score dot
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsq (t : ℕ) : sqNorm (fun i => -ξ t i) = sqNorm (ξ t) := by
    simp [sqNorm]
  simp_rw [hneg, hsq, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hvector
  have hmore := mul_le_mul_of_nonneg_left (sum_sq_mono hNU ξ) (sq_nonneg γ)
  rw [← sub_le_iff_le_add, le_div_iff₀ hγ]
  unfold H at *
  linarith only [hscalar,hvector,hy₀,hmore]

/-- A deterministic simultaneous prefix inequality. -/
theorem oracle_prefix {d N U : ℕ} (hNU : N ≤ U)
    (P : (Fin d → ℝ) → Fin d → ℝ) (u : Fin d → ℝ)
    (η D bias γ : ℝ) (hη : 0 < η) (hγ : 0 < γ)
    (z y F Fhat b ξ : ℕ → Fin d → ℝ) (a : ℕ → ℝ)
    (hne : ∀ w c, sqDist (P w) (P c) ≤ sqDist w c)
    (hfix : P u = u) (hy : ∀ t, y (t+1) = P (fun i => y t i + γ*ξ t i))
    (hy₀ : sqDist (y 0) u ≤ D^2) (hd : ∀ t, sqDist (y t) (z t) ≤ D^2)
    (ha₀ : a 0 = 1) (ha : ∀ t, a (t+1) = clip (a t+γ*score (ξ t) (y t) (z t)/D^2))
    (hz : ∀ t, z (t+1) = P (fun i => z t i - η*Fhat t i))
    (hz₀ : sqDist (z 0) u ≤ D^2)
    (horacle : ∀ t i, Fhat t i = F t i + b t i + ξ t i)
    (hb : ∀ t, Real.sqrt (sqNorm (b t)) ≤ bias)
    (hdiam : ∀ t, Real.sqrt (sqDist (z t) u) ≤ D) :
    (∑ t ∈ Finset.range N, score (F t) (z t) u) ≤
      (D^2+η^2 * ∑ t ∈ Finset.range U, sqNorm (Fhat t))/(2*η) +
      (N : ℝ)*D*bias +
      (D^2+γ^2 * ∑ t ∈ Finset.range U, sqNorm (ξ t))/γ +
        ∑ t ∈ Finset.range U, a t * score (ξ t) (y t) (z t) := by
  have hnoise := noise_prefix hNU P u D γ hγ z y ξ a hne hfix hy hy₀ hd ha₀ ha
  have hr := projected_regret_bound P z Fhat u η D N hη hne hz hfix hz₀
  have hreg : (∑ t ∈ Finset.range N, score (Fhat t) (z t) u) ≤
      (D^2+η^2 * ∑ t ∈ Finset.range U, sqNorm (Fhat t))/(2*η) :=
    hr.trans (div_le_div_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_sq_mono hNU Fhat)
        (sq_nonneg η))) (by positivity))
  have hbi : -(∑ t ∈ Finset.range N, score (b t) (z t) u) ≤ (N:ℝ)*D*bias := by
    have hbi' := pointwise_bias_sum (T := N) (fun t (_ : Unit) => b t)
      (fun t _ => z t) {u} D bias (fun t _ => hb t)
      (by intro _ t v hv; rw [Set.mem_singleton_iff] at hv; subst v; exact hdiam t)
      () u rfl
    simpa only [score, ← Fin.sum_univ_eq_sum_range] using hbi'
  have hdec (t : ℕ) : score (F t) (z t) u =
      score (Fhat t) (z t) u - score (b t) (z t) u - score (ξ t) (z t) u := by
    unfold score dot
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [horacle]
    ring
  simp_rw [hdec, Finset.sum_sub_distrib]
  linarith only [hnoise,hreg,hbi]

end

end IndirectMultipliers.HardBudget
