import IndirectMultipliers.StrongLagrangian
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Quadratic growth of a strongly concave function at a maximizer over a
convex domain. -/

namespace IndirectMultipliers.StrongGrowth

open Filter Topology

theorem quadratic_growth_of_strongConcaveOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) (f : E → ℝ) (mu : ℝ)
    (hstrong : StrongConcaveOn X mu f)
    (xstar : E) (hxstar : xstar ∈ X)
    (hmax : ∀ x ∈ X, f x ≤ f xstar)
    (x : E) (hx : x ∈ X) :
    mu * ‖x - xstar‖ ^ 2 / 2 ≤ f xstar - f x := by
  let t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have ht (k : ℕ) : 0 < t k := by
    dsimp [t]
    positivity
  have htone (k : ℕ) : t k ≤ 1 := by
    dsimp [t]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).2
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hstep (k : ℕ) :
      (1 - t k) * (mu / 2 * ‖x - xstar‖ ^ 2) ≤
        f xstar - f x := by
    have ha : 0 ≤ 1 - t k := by linarith [htone k]
    have hsum : (1 - t k) + t k = 1 := by ring
    have hz : (1 - t k) • xstar + t k • x ∈ X :=
      hstrong.1 hxstar hx ha (ht k).le hsum
    have hs := hstrong.2 hxstar hx ha (ht k).le hsum
    change (1 - t k) • f xstar + t k • f x +
      (1 - t k) * t k * (mu / 2 * ‖xstar - x‖ ^ 2) ≤
        f ((1 - t k) • xstar + t k • x) at hs
    rw [norm_sub_rev] at hs
    simp only [smul_eq_mul] at hs
    have hbound := hs.trans (hmax _ hz)
    have hmul :
        t k * ((1 - t k) * (mu / 2 * ‖x - xstar‖ ^ 2)) ≤
          t k * (f xstar - f x) := by
      nlinarith [hbound]
    exact (mul_le_mul_left (ht k)).mp hmul
  have htendsto : Tendsto t Filter.atTop (nhds 0) := by
    simpa [t] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hleft : Tendsto
      (fun k => (1 - t k) * (mu / 2 * ‖x - xstar‖ ^ 2))
      Filter.atTop (nhds (mu / 2 * ‖x - xstar‖ ^ 2)) := by
    convert (tendsto_const_nhds.sub htendsto).mul tendsto_const_nhds using 1
    ring_nf
  have hlim : mu / 2 * ‖x - xstar‖ ^ 2 ≤ f xstar - f x :=
    le_of_tendsto' hleft hstep
  nlinarith

/-- The paper's squared-distance premise follows from strong concavity of
utility, convex constraints, and the primal saddle inequality. -/
theorem saddle_quadratic_growth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (X : Set E) (U : E → ℝ)
    (g : E → Fin m → ℝ)
    (lamstar : Fin m → ℝ) (mu : ℝ)
    (hU : StrongConcaveOn X mu U)
    (hg : ∀ r, ConvexOn ℝ X (fun x => g x r))
    (hlamstar : ∀ r, 0 ≤ lamstar r)
    (xstar : E) (hxstar : xstar ∈ X)
    (hsaddle : ∀ x ∈ X,
      IndirectMultipliers.lagrangian U g x lamstar ≤
        IndirectMultipliers.lagrangian U g xstar lamstar)
    (x : E) (hx : x ∈ X) :
    mu * ‖x - xstar‖ ^ 2 / 2 ≤
      IndirectMultipliers.lagrangian U g xstar lamstar -
        IndirectMultipliers.lagrangian U g x lamstar :=
  quadratic_growth_of_strongConcaveOn X
    (fun y => IndirectMultipliers.lagrangian U g y lamstar) mu
    (StrongLagrangian.lagrangian_strongConcaveOn X U g lamstar mu
      hU hg hlamstar)
    xstar hxstar hsaddle x hx

end IndirectMultipliers.StrongGrowth
