import IndirectMultipliers.PrimalOptimum
import IndirectMultipliers.ConcreteSlater
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic

/-! Strong duality from compact convex primal geometry and strict Slater
feasibility, via separation of the open upper image. -/

namespace IndirectMultipliers.SlaterDuality

open Filter Topology

variable {E : Type*} [TopologicalSpace E] [T2Space E] [AddCommGroup E] [Module ℝ E]

def strictUpperImage {m : ℕ}
    (X : Set E) (U : E → ℝ)
    (g : E → Fin m → ℝ) :
    Set ((Fin m → ℝ) × ℝ) :=
  {p | ∃ x ∈ X, (∀ r, g x r < p.1 r) ∧ p.2 < U x}

private theorem weighted_lt (a b x y u v : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hxu : x < u) (hyv : y < v) :
    a * x + b * y < a * u + b * v := by
  by_cases ha0 : 0 < a
  · have h1 := mul_lt_mul_of_pos_left hxu ha0
    have h2 := mul_le_mul_of_nonneg_left (le_of_lt hyv) hb
    linarith
  · have hazero : a = 0 := le_antisymm (le_of_not_gt ha0) ha
    have hbpos : 0 < b := by linarith
    have h2 := mul_lt_mul_of_pos_left hyv hbpos
    simp [hazero] at *
    exact h2

omit [TopologicalSpace E] [T2Space E] in
theorem strictUpperImage_convex {m : ℕ}
    (X : Set E) (U : E → ℝ)
    (g : E → Fin m → ℝ)
    (hX : Convex ℝ X)
    (hU : ConcaveOn ℝ X U)
    (hg : ∀ r, ConvexOn ℝ X (fun x => g x r)) :
    Convex ℝ (strictUpperImage X U g) := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨x, hx, hgxp, hUp⟩
  rcases hq with ⟨y, hy, hgyq, hUq⟩
  let z := a • x + b • y
  have hz : z ∈ X := hX hx hy ha hb hab
  have hconstraint (r : Fin m) :
      g z r < a * p.1 r + b * q.1 r := by
    have hconv := (hg r).2 hx hy ha hb hab
    have hstrict := weighted_lt a b (g x r) (g y r)
      (p.1 r) (q.1 r) ha hb hab (hgxp r) (hgyq r)
    simpa [z, smul_eq_mul] using hconv.trans_lt hstrict
  have hutility : a * p.2 + b * q.2 < U z := by
    have hstrict := weighted_lt a b p.2 q.2 (U x) (U y)
      ha hb hab hUp hUq
    have hconc := hU.2 hx hy ha hb hab
    exact hstrict.trans_le (by simpa [z, smul_eq_mul] using hconc)
  refine ⟨z, hz, ?_, ?_⟩
  · intro r
    simpa [smul_eq_mul] using hconstraint r
  · simpa [smul_eq_mul] using hutility

omit [TopologicalSpace E] [T2Space E] [AddCommGroup E] [Module ℝ E] in
theorem strictUpperImage_isOpen {m : ℕ}
    (X : Set E) (U : E → ℝ)
    (g : E → Fin m → ℝ) :
    IsOpen (strictUpperImage X U g) := by
  have hsingle (x : E) :
      IsOpen {p : (Fin m → ℝ) × ℝ |
        (∀ r, g x r < p.1 r) ∧ p.2 < U x} := by
    have hconstraint : IsOpen {p : (Fin m → ℝ) × ℝ |
        ∀ r, g x r < p.1 r} := by
      have heq : {p : (Fin m → ℝ) × ℝ | ∀ r, g x r < p.1 r} =
          ⋂ r : Fin m, {p | g x r < p.1 r} := by
        ext p
        simp
      rw [heq]
      exact isOpen_iInter_of_finite (fun r =>
        isOpen_lt continuous_const ((continuous_apply r).comp continuous_fst))
    exact hconstraint.inter (isOpen_lt continuous_snd continuous_const)
  have heq : strictUpperImage X U g =
      ⋃ x ∈ X, {p : (Fin m → ℝ) × ℝ |
        (∀ r, g x r < p.1 r) ∧ p.2 < U x} := by
    ext p
    simp only [strictUpperImage, Set.mem_setOf_eq, Set.mem_iUnion]
    aesop
  rw [heq]
  exact isOpen_iUnion (fun x => isOpen_iUnion (fun _ => hsingle x))

omit [TopologicalSpace E] [T2Space E] [AddCommGroup E] [Module ℝ E] in
theorem optimum_not_mem_strictUpperImage {m : ℕ}
    (X : Set E) (U : E → ℝ)
    (g : E → Fin m → ℝ)
    (xstar : E)
    (hoptimal : ∀ x ∈ X, (∀ r, g x r ≤ 0) → U x ≤ U xstar) :
    ((fun _ : Fin m => 0), U xstar) ∉ strictUpperImage X U g := by
  rintro ⟨x, hx, hg, hU⟩
  have hfeas : ∀ r, g x r ≤ 0 := fun r => le_of_lt (hg r)
  exact (not_lt_of_ge (hoptimal x hx hfeas)) hU

/- The strict convex upper image can be separated from the optimal feasible
value by a continuous real linear functional. -/
omit [TopologicalSpace E] [T2Space E] in
theorem exists_strict_separator {m : ℕ}
    (X : Set E) (U : E → ℝ)
    (g : E → Fin m → ℝ)
    (hX : Convex ℝ X) (hU : ConcaveOn ℝ X U)
    (hg : ∀ r, ConvexOn ℝ X (fun x => g x r))
    (xstar : E)
    (hoptimal : ∀ x ∈ X, (∀ r, g x r ≤ 0) → U x ≤ U xstar) :
    ∃ f : ((Fin m → ℝ) × ℝ) →L[ℝ] ℝ,
      ∀ p ∈ strictUpperImage X U g,
        f p < f ((fun _ : Fin m => 0), U xstar) := by
  exact geometric_hahn_banach_open_point
    (strictUpperImage_convex X U g hX hU hg)
    (strictUpperImage_isOpen X U g)
    (optimum_not_mem_strictUpperImage X U g xstar hoptimal)

private theorem vertical_eval {m : ℕ}
    (f : ((Fin m → ℝ) × ℝ) →L[ℝ] ℝ) (t : ℝ) :
    f ((fun _ : Fin m => 0), t) =
      t * f ((fun _ : Fin m => 0), 1) := by
  have hvector : ((fun _ : Fin m => 0), t) =
      t • (((fun _ : Fin m => 0), 1) : (Fin m → ℝ) × ℝ) := by
    ext i <;> simp
  rw [hvector, map_smul, smul_eq_mul]

/- Slater strict feasibility rules out a vertical separator: its coefficient
on utility is strictly positive. -/
omit [TopologicalSpace E] [T2Space E] [AddCommGroup E] [Module ℝ E] in
theorem separator_utility_coefficient_pos {m : ℕ}
    (X : Set E) (U : E → ℝ)
    (g : E → Fin m → ℝ)
    (x₀ xstar : E) (sigma : ℝ)
    (hsigma : 0 < sigma) (hx₀ : x₀ ∈ X)
    (hslater : ∀ r, g x₀ r ≤ -sigma)
    (hoptimal : ∀ x ∈ X, (∀ r, g x r ≤ 0) → U x ≤ U xstar)
    (f : ((Fin m → ℝ) × ℝ) →L[ℝ] ℝ)
    (hsep : ∀ p ∈ strictUpperImage X U g,
      f p < f ((fun _ : Fin m => 0), U xstar)) :
    0 < f ((fun _ : Fin m => 0), 1) := by
  have hslater₀ (r : Fin m) : g x₀ r < 0 := by
    linarith [hslater r]
  have hU₀ : U x₀ ≤ U xstar :=
    hoptimal x₀ hx₀ (fun r => le_of_lt (hslater₀ r))
  have hmem : ((fun _ : Fin m => 0), U x₀ - 1) ∈
      strictUpperImage X U g := by
    exact ⟨x₀, hx₀, hslater₀, by norm_num⟩
  have h := hsep _ hmem
  rw [vertical_eval f (U x₀ - 1), vertical_eval f (U xstar)] at h
  nlinarith

/- The separator is nonpositive in every nonnegative constraint direction. -/
omit [TopologicalSpace E] [T2Space E] [AddCommGroup E] [Module ℝ E] in
theorem separator_constraint_nonpos {m : ℕ}
    (X : Set E) (U : E → ℝ)
    (g : E → Fin m → ℝ)
    (x₀ xstar : E) (sigma : ℝ)
    (hsigma : 0 < sigma) (hx₀ : x₀ ∈ X)
    (hslater : ∀ r, g x₀ r ≤ -sigma)
    (f : ((Fin m → ℝ) × ℝ) →L[ℝ] ℝ)
    (hsep : ∀ p ∈ strictUpperImage X U g,
      f p < f ((fun _ : Fin m => 0), U xstar))
    (w : Fin m → ℝ) (hw : ∀ r, 0 ≤ w r) :
    f (w, 0) ≤ 0 := by
  by_contra hnot
  have hα : 0 < f (w, 0) := lt_of_not_ge hnot
  let p₀ : (Fin m → ℝ) × ℝ := ((fun _ => 0), U x₀ - 1)
  let c : ℝ := f ((fun _ : Fin m => 0), U xstar)
  have hslater₀ (r : Fin m) : g x₀ r < 0 := by
    linarith [hslater r]
  have hp₀ : p₀ ∈ strictUpperImage X U g :=
    ⟨x₀, hx₀, hslater₀, by dsimp [p₀]; linarith⟩
  have hbase := hsep p₀ hp₀
  let t : ℝ := (c - f p₀ + 1) / f (w, 0)
  have ht : 0 < t := by
    apply div_pos
    · dsimp [c]
      linarith
    · exact hα
  let p : (Fin m → ℝ) × ℝ :=
    ((fun r => t * w r), U x₀ - 1)
  have hp : p ∈ strictUpperImage X U g := by
    refine ⟨x₀, hx₀, ?_, by dsimp [p]; linarith⟩
    intro r
    exact lt_of_lt_of_le (hslater₀ r) (mul_nonneg ht.le (hw r))
  have hp_eq : p = t • (w, (0 : ℝ)) + p₀ := by
    ext r <;> simp [p, p₀, smul_eq_mul]
  have hfeval : f p = t * f (w, 0) + f p₀ := by
    rw [hp_eq, map_add, map_smul, smul_eq_mul]
  have hta : t * f (w, 0) = c - f p₀ + 1 := by
    dsimp [t]
    field_simp [ne_of_gt hα]
  have hnew := hsep p hp
  rw [hfeval] at hnew
  dsimp [c] at hta
  linarith

/- By approaching the non-strict constraint and utility values through the
strict upper image, the separating inequality holds at every modeled point. -/
omit [TopologicalSpace E] [T2Space E] [AddCommGroup E] [Module ℝ E] in
theorem separator_bounds_original_values {m : ℕ}
    (X : Set E) (U : E → ℝ)
    (g : E → Fin m → ℝ)
    (xstar : E)
    (f : ((Fin m → ℝ) × ℝ) →L[ℝ] ℝ)
    (hsep : ∀ p ∈ strictUpperImage X U g,
      f p < f ((fun _ : Fin m => 0), U xstar))
    (x : E) (hx : x ∈ X) :
    f (g x, U x) ≤ f ((fun _ : Fin m => 0), U xstar) := by
  let eps : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  let p : ℕ → (Fin m → ℝ) × ℝ := fun k =>
    ((fun r => g x r + eps k), U x - eps k)
  have heps (k : ℕ) : 0 < eps k := by
    dsimp [eps]
    positivity
  have hp (k : ℕ) : p k ∈ strictUpperImage X U g := by
    refine ⟨x, hx, ?_, ?_⟩
    · intro r
      dsimp [p]
      linarith [heps k]
    · dsimp [p]
      linarith [heps k]
  have heps_tendsto : Tendsto eps Filter.atTop (nhds 0) := by
    simpa [eps] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hp_tendsto : Tendsto p Filter.atTop (nhds (g x, U x)) := by
    rw [nhds_prod_eq]
    apply Filter.Tendsto.prodMk
    · apply tendsto_pi_nhds.mpr
      intro r
      simpa [p] using (tendsto_const_nhds.add heps_tendsto :
        Tendsto (fun k => g x r + eps k) Filter.atTop (nhds (g x r + 0)))
    · simpa [p] using (tendsto_const_nhds.sub heps_tendsto :
        Tendsto (fun k => U x - eps k) Filter.atTop (nhds (U x - 0)))
  have hf_tendsto : Tendsto (fun k => f (p k)) Filter.atTop
      (nhds (f (g x, U x))) :=
    f.continuous.tendsto (g x, U x) |>.comp hp_tendsto
  exact le_of_tendsto' hf_tendsto (fun k => le_of_lt (hsep (p k) (hp k)))

private theorem separator_linear_representation
    {m : ℕ} (f : ((Fin m → ℝ) × ℝ) →L[ℝ] ℝ)
    (a : Fin m → ℝ) (t : ℝ) :
    f (a, t) =
      (∑ r : Fin m, a r * f ((fun j => if r = j then (1 : ℝ) else 0), 0)) +
        t * f ((fun _ : Fin m => 0), 1) := by
  have hsum (s : Finset (Fin m)) :
      s.sum (fun r => a r •
        ((fun j : Fin m => if r = j then (1 : ℝ) else 0), (0 : ℝ))) =
      (s.sum (fun r => a r •
        (fun j : Fin m => if r = j then (1 : ℝ) else 0)), (0 : ℝ)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert r s hr ih =>
        simp only [Finset.sum_insert hr]
        rw [ih]
        ext i <;> simp [smul_eq_mul]
  have hpair : (a, (0 : ℝ)) =
      ∑ r : Fin m, a r • ((fun j : Fin m => if r = j then (1 : ℝ) else 0), (0 : ℝ)) := by
    rw [hsum]
    congr 1
    ext i
    simp [Finset.sum_apply, Finset.sum_ite_eq']
  have hfull : (a, t) = (a, (0 : ℝ)) + ((fun _ : Fin m => 0), t) := by
    ext i <;> simp
  rw [hfull, map_add, hpair, map_sum, vertical_eval]
  apply congrArg (fun z : ℝ => z + t * f ((fun _ : Fin m => 0), 1))
  apply Finset.sum_congr rfl
  intro r hr
  change f (a r • ((fun j : Fin m => if r = j then (1 : ℝ) else 0), (0 : ℝ))) =
    a r * f ((fun j : Fin m => if r = j then (1 : ℝ) else 0), (0 : ℝ))
  rw [map_smul, smul_eq_mul]

/-- Compact convex primal domain, concavity/convexity, and strict Slater
feasibility yield an attained primal optimum and a nonnegative multiplier
with the exact saddle inequalities. -/
theorem exists_saddle_of_compact_convex_slater {m : ℕ}
    (X : Set E) (hcompact : IsCompact X) (hconvex : Convex ℝ X)
    (U : E → ℝ) (hUcont : ContinuousOn U X)
    (hUconc : ConcaveOn ℝ X U)
    (g : E → Fin m → ℝ)
    (hgcont : ∀ r, ContinuousOn (fun x => g x r) X)
    (hgconv : ∀ r, ConvexOn ℝ X (fun x => g x r))
    (x₀ : E) (hx₀ : x₀ ∈ X)
    (sigma : ℝ) (hsigma : 0 < sigma)
    (hslater : ∀ r, g x₀ r ≤ -sigma) :
    ∃ xstar ∈ X, (∀ r, g xstar r ≤ 0) ∧
      ∃ lamstar : Fin m → ℝ,
        (∀ r, 0 ≤ lamstar r) ∧
        (∀ x ∈ X, lagrangian U g x lamstar ≤ U xstar) ∧
        lagrangian U g xstar lamstar = U xstar ∧
        (∀ v : Fin m → ℝ, (∀ r, 0 ≤ v r) →
          U xstar ≤ lagrangian U g xstar v) := by
  obtain ⟨xstar, hxstar, hfeasstar, hoptimal⟩ :=
    PrimalOptimum.exists_primal_optimum X hcompact U hUcont g hgcont
      x₀ hx₀ (fun r => by linarith [hslater r])
  obtain ⟨f, hsep⟩ :=
    exists_strict_separator X U g hconvex hUconc hgconv xstar hoptimal
  let β : ℝ := f ((fun _ : Fin m => 0), 1)
  let α : Fin m → ℝ := fun r =>
    f ((fun j => if r = j then (1 : ℝ) else 0), 0)
  let lamstar : Fin m → ℝ := fun r => -α r / β
  have hβ : 0 < β :=
    separator_utility_coefficient_pos X U g x₀ xstar sigma hsigma
      hx₀ hslater hoptimal f hsep
  have hα (r : Fin m) : α r ≤ 0 := by
    dsimp [α]
    apply separator_constraint_nonpos X U g x₀ xstar sigma
      hsigma hx₀ hslater f hsep
    intro j
    split_ifs <;> norm_num
  have hlamstar (r : Fin m) : 0 ≤ lamstar r := by
    dsimp [lamstar]
    exact div_nonneg (neg_nonneg.mpr (hα r)) hβ.le
  have hcoeff (r : Fin m) : α r = -β * lamstar r := by
    dsimp [lamstar]
    field_simp [ne_of_gt hβ]
  have hbound (x : E) (hx : x ∈ X) :
      lagrangian U g x lamstar ≤ U xstar := by
    have hsepbound := separator_bounds_original_values X U g xstar
      f hsep x hx
    rw [separator_linear_representation f (g x) (U x),
      vertical_eval f (U xstar)] at hsepbound
    have hsum :
        (∑ r : Fin m, g x r * α r) =
          -β * (∑ r : Fin m, lamstar r * g x r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [hcoeff r]
      ring
    change (∑ r : Fin m, g x r * α r) + U x * β ≤
      U xstar * β at hsepbound
    rw [hsum] at hsepbound
    have hmul :
        (U x - ∑ r : Fin m, lamstar r * g x r) * β ≤ U xstar * β := by
      nlinarith
    exact (mul_le_mul_right hβ).mp hmul
  have hstar_sum : (∑ r : Fin m, lamstar r * g xstar r) ≤ 0 := by
    apply Finset.sum_nonpos
    intro r hr
    exact mul_nonpos_of_nonneg_of_nonpos (hlamstar r) (hfeasstar r)
  have hstar_eq : lagrangian U g xstar lamstar = U xstar := by
    have hb := hbound xstar hxstar
    unfold lagrangian at hb ⊢
    linarith
  refine ⟨xstar, hxstar, hfeasstar, lamstar, hlamstar, hbound,
    hstar_eq, ?_⟩
  intro v hv
  have hsum : (∑ r : Fin m, v r * g xstar r) ≤ 0 := by
    apply Finset.sum_nonpos
    intro r hr
    exact mul_nonpos_of_nonneg_of_nonpos (hv r) (hfeasstar r)
  unfold lagrangian
  linarith

/-- The Slater cap places a genuine saddle multiplier in the open interior of
the chosen nonnegative dual box. -/
theorem exists_saddle_in_restricted_box {m : ℕ}
    (X : Set E) (hcompact : IsCompact X) (hconvex : Convex ℝ X)
    (U : E → ℝ) (hUcont : ContinuousOn U X)
    (hUconc : ConcaveOn ℝ X U)
    (g : E → Fin m → ℝ)
    (hgcont : ∀ r, ContinuousOn (fun x => g x r) X)
    (hgconv : ∀ r, ConvexOn ℝ X (fun x => g x r))
    (x₀ : E) (hx₀ : x₀ ∈ X)
    (sigma : ℝ) (hsigma : 0 < sigma)
    (hslater : ∀ r, g x₀ r ≤ -sigma)
    (Umax B : ℝ) (hUmax : ∀ x ∈ X, U x ≤ Umax)
    (hB : (Umax - U x₀) / sigma < B) :
    ∃ xstar ∈ X, (∀ r, g xstar r ≤ 0) ∧
      ∃ lamstar : Fin m → ℝ,
        (∀ r, 0 ≤ lamstar r ∧ lamstar r < B) ∧
        (∀ x ∈ X, lagrangian U g x lamstar ≤ U xstar) ∧
        lagrangian U g xstar lamstar = U xstar ∧
        (∀ v : Fin m → ℝ, (∀ r, 0 ≤ v r ∧ v r ≤ B) →
          U xstar ≤ lagrangian U g xstar v) := by
  obtain ⟨xstar, hxstar, hfeasstar, lamstar, hlamstar, hsaddle,
      hstar, hdual⟩ :=
    exists_saddle_of_compact_convex_slater X hcompact hconvex U hUcont
      hUconc g hgcont hgconv x₀ hx₀ sigma hsigma hslater
  have hupper : lagrangian U g x₀ lamstar ≤ Umax :=
    (hsaddle x₀ hx₀).trans (hUmax xstar hxstar)
  have hbox := ConcreteSlater.multiplier_in_restricted_box
    U g x₀ lamstar sigma Umax B hsigma hslater hlamstar hupper hB
  exact ⟨xstar, hxstar, hfeasstar, lamstar, hbox, hsaddle, hstar,
    fun v hv => hdual v (fun r => (hv r).1)⟩

end IndirectMultipliers.SlaterDuality


