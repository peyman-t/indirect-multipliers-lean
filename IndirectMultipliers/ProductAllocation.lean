import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! The manuscript's finite Cartesian allocation domain and separable
objective/consumption preserve compactness, convexity and the appropriate
curvature properties even when block dimensions vary by agent. -/

namespace IndirectMultipliers.ProductAllocation

open scoped BigOperators

variable {N : ℕ} (d : Fin N → ℕ)

abbrev Block (s : Fin N) := Fin (d s) → ℝ
abbrev Allocation := ∀ s : Fin N, Block d s

def allocationSet (Xs : ∀ s : Fin N, Set (Block d s)) :
    Set (Allocation d) := Set.pi Set.univ Xs

theorem allocationSet_compact
    (Xs : ∀ s : Fin N, Set (Block d s))
    (hcompact : ∀ s, IsCompact (Xs s)) :
    IsCompact (allocationSet d Xs) := by
  exact isCompact_univ_pi hcompact

theorem allocationSet_convex
    (Xs : ∀ s : Fin N, Set (Block d s))
    (hconvex : ∀ s, Convex ℝ (Xs s)) :
    Convex ℝ (allocationSet d Xs) := by
  exact convex_pi (by intro s _; exact hconvex s)

def separableUtility (Us : ∀ s : Fin N, Block d s → ℝ)
    (x : Allocation d) : ℝ := ∑ s : Fin N, Us s (x s)

def separableConsumption (as : ∀ s : Fin N, Block d s → ℝ)
    (c : ℝ) (x : Allocation d) : ℝ :=
  (∑ s : Fin N, as s (x s)) - c

theorem separableUtility_concaveOn
    (Xs : ∀ s : Fin N, Set (Block d s))
    (Us : ∀ s : Fin N, Block d s → ℝ)
    (hconvex : ∀ s, Convex ℝ (Xs s))
    (hconcave : ∀ s, ConcaveOn ℝ (Xs s) (Us s)) :
    ConcaveOn ℝ (allocationSet d Xs) (separableUtility d Us) := by
  refine ⟨allocationSet_convex d Xs hconvex, ?_⟩
  intro x hx y hy a b ha hb hab
  have hterm (s : Fin N) :
      a * Us s (x s) + b * Us s (y s) ≤
        Us s ((a • x + b • y) s) := by
    have hs := (hconcave s).2 (hx s (Set.mem_univ s))
      (hy s (Set.mem_univ s)) ha hb hab
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hs
  have hsum := Finset.sum_le_sum
    (s := Finset.univ) (fun s _ => hterm s)
  unfold separableUtility
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum ⊢
  exact hsum

theorem separableConsumption_convexOn
    (Xs : ∀ s : Fin N, Set (Block d s))
    (as : ∀ s : Fin N, Block d s → ℝ) (c : ℝ)
    (hconvex : ∀ s, Convex ℝ (Xs s))
    (hlocal : ∀ s, ConvexOn ℝ (Xs s) (as s)) :
    ConvexOn ℝ (allocationSet d Xs) (separableConsumption d as c) := by
  refine ⟨allocationSet_convex d Xs hconvex, ?_⟩
  intro x hx y hy a b ha hb hab
  have hterm (s : Fin N) :
      as s ((a • x + b • y) s) ≤
        a * as s (x s) + b * as s (y s) := by
    have hs := (hlocal s).2 (hx s (Set.mem_univ s))
      (hy s (Set.mem_univ s)) ha hb hab
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hs
  have hsum := Finset.sum_le_sum
    (s := Finset.univ) (fun s _ => hterm s)
  unfold separableConsumption
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum ⊢
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith

theorem separableUtility_continuousOn
    (Xs : ∀ s : Fin N, Set (Block d s))
    (Us : ∀ s : Fin N, Block d s → ℝ)
    (hcont : ∀ s, ContinuousOn (Us s) (Xs s)) :
    ContinuousOn (separableUtility d Us) (allocationSet d Xs) := by
  let X := allocationSet d Xs
  have hsingle (s : Fin N) :
      ContinuousOn (fun x : Allocation d => Us s (x s)) X :=
    (hcont s).comp ((continuous_apply s).continuousOn)
      (by intro x hx; exact hx s (Set.mem_univ s))
  have hsum (a : Finset (Fin N)) :
      ContinuousOn (fun x : Allocation d => ∑ s ∈ a, Us s (x s)) X := by
    induction a using Finset.induction_on with
    | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : Allocation d => (0 : ℝ)) X)
    | @insert s a hs ih =>
        simpa [Finset.sum_insert hs] using (hsingle s).add ih
  simpa [separableUtility, X] using hsum Finset.univ

theorem separableConsumption_continuousOn
    (Xs : ∀ s : Fin N, Set (Block d s))
    (as : ∀ s : Fin N, Block d s → ℝ) (c : ℝ)
    (hcont : ∀ s, ContinuousOn (as s) (Xs s)) :
    ContinuousOn (separableConsumption d as c) (allocationSet d Xs) := by
  have h := separableUtility_continuousOn d Xs as hcont
  simpa [separableConsumption, separableUtility] using
    h.sub (continuousOn_const : ContinuousOn (fun _ : Allocation d => c)
      (allocationSet d Xs))

theorem separableUtility_maximum_exists
    (Xs : ∀ s : Fin N, Set (Block d s))
    (Us : ∀ s : Fin N, Block d s → ℝ)
    (hcompact : ∀ s, IsCompact (Xs s))
    (hcont : ∀ s, ContinuousOn (Us s) (Xs s))
    (x₀ : Allocation d) (hx₀ : x₀ ∈ allocationSet d Xs) :
    ∃ x ∈ allocationSet d Xs,
      ∀ y ∈ allocationSet d Xs,
        separableUtility d Us y ≤ separableUtility d Us x := by
  obtain ⟨x, hx, hmax⟩ :=
    (allocationSet_compact d Xs hcompact).exists_isMaxOn
      ⟨x₀, hx₀⟩ (separableUtility_continuousOn d Xs Us hcont)
  exact ⟨x, hx, fun y hy => hmax hy⟩

end IndirectMultipliers.ProductAllocation
