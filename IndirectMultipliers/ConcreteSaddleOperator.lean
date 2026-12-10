import IndirectMultipliers.ProjectedRegret
import IndirectMultipliers.PrimalDual
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! Concrete finite-coordinate saddle operator for the manuscript's Lagrangian. -/

namespace IndirectMultipliers.ConcreteSaddleOperator

open IndirectMultipliers.ProjectedRegret

noncomputable def dotCLM {n : ℕ} (a : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, a i • (ContinuousLinearMap.proj i)

theorem dotCLM_apply {n : ℕ} (a v : Fin n → ℝ) :
    dotCLM a v = dot a v := by
  simp [dotCLM, dot, Finset.sum_apply, smul_eq_mul]

noncomputable def primalDerivative {n m : ℕ}
    (gradU : Fin n → ℝ) (gradG : Fin m → Fin n → ℝ)
    (lam : Fin m → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  dotCLM gradU - ∑ r : Fin m, lam r • dotCLM (gradG r)

noncomputable def dualDerivative {m : ℕ}
    (gval : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  -dotCLM gval

theorem lagrangian_hasFDerivAt_primal {n m : ℕ}
    (U : (Fin n → ℝ) → ℝ)
    (g : (Fin n → ℝ) → Fin m → ℝ)
    (x : Fin n → ℝ) (lam : Fin m → ℝ)
    (gradU : Fin n → ℝ) (gradG : Fin m → Fin n → ℝ)
    (hU : HasFDerivAt U (dotCLM gradU) x)
    (hg : ∀ r, HasFDerivAt (fun y => g y r)
      (dotCLM (gradG r)) x) :
    HasFDerivAt (fun y => IndirectMultipliers.lagrangian U g y lam)
      (primalDerivative gradU gradG lam) x := by
  have hsum : HasFDerivAt (fun y : Fin n → ℝ =>
      ∑ r : Fin m, lam r * g y r)
      (∑ r : Fin m, lam r • dotCLM (gradG r)) x := by
    exact HasFDerivAt.sum (fun r _ => (hg r).const_mul (lam r))
  exact hU.sub hsum

theorem lagrangian_hasFDerivAt_dual {n m : ℕ}
    (U : (Fin n → ℝ) → ℝ)
    (g : (Fin n → ℝ) → Fin m → ℝ)
    (x : Fin n → ℝ) (lam : Fin m → ℝ) :
    HasFDerivAt (fun v => IndirectMultipliers.lagrangian U g x v)
      (dualDerivative (g x)) lam := by
  have h := ((dotCLM (g x)).hasFDerivAt (x := lam)).const_sub (U x)
  have heq : (fun v => IndirectMultipliers.lagrangian U g x v) =
      (fun v => U x - dotCLM (g x) v) := by
    funext v
    simp [IndirectMultipliers.lagrangian, dotCLM_apply, dot]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq]
  exact h

/-- The Euclidean inner product splits across the primal and dual blocks. -/
theorem dot_append {n m : ℕ}
    (a c : Fin n → ℝ) (b d : Fin m → ℝ) :
    dot (Fin.append a b) (Fin.append c d) = dot a c + dot b d := by
  unfold dot
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

def saddleOperator {n m : ℕ}
    (gradU : Fin n → ℝ) (gradG : Fin m → Fin n → ℝ)
    (gval lam : Fin m → ℝ) : Fin (n + m) → ℝ :=
  Fin.append
    (fun i => -gradU i + ∑ r : Fin m, lam r * gradG r i)
    (fun r => -gval r)

/-- Finite-coordinate expansion of the paper's
`F=(-∇U+Σ_r λ_r∇g_r,-g)` saddle operator. -/
theorem saddleOperator_dot_difference {n m : ℕ}
    (gradU : Fin n → ℝ) (gradG : Fin m → Fin n → ℝ)
    (gval : Fin m → ℝ)
    (x u : Fin n → ℝ) (lam v : Fin m → ℝ) :
    dot (saddleOperator gradU gradG gval lam)
      (fun k => Fin.append x lam k - Fin.append u v k) =
    dot gradU (fun i => u i - x i) -
      (∑ r : Fin m, lam r * dot (gradG r) (fun i => u i - x i)) +
      (∑ r : Fin m, gval r * (v r - lam r)) := by
  have hprice :
      (∑ i : Fin n,
        (∑ r : Fin m, lam r * gradG r i) * (u i - x i)) =
      ∑ r : Fin m, lam r *
        (∑ i : Fin n, gradG r i * (u i - x i)) := by
    calc
      _ = ∑ i : Fin n, ∑ r : Fin m,
          (lam r * gradG r i) * (u i - x i) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_mul]
      _ = ∑ r : Fin m, ∑ i : Fin n,
          (lam r * gradG r i) * (u i - x i) := Finset.sum_comm
      _ = ∑ r : Fin m, lam r *
          (∑ i : Fin n, gradG r i * (u i - x i)) := by
            apply Finset.sum_congr rfl
            intro r _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
  unfold dot saddleOperator
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  have hfirst :
      (∑ i : Fin n,
        (-gradU i + ∑ r : Fin m, lam r * gradG r i) *
          (x i - u i)) =
      (∑ i : Fin n, gradU i * (u i - x i)) -
        ∑ r : Fin m, lam r *
          (∑ i : Fin n, gradG r i * (u i - x i)) := by
    calc
      _ = ∑ i : Fin n,
          (gradU i * (u i - x i) -
            (∑ r : Fin m, lam r * gradG r i) * (u i - x i)) := by
              apply Finset.sum_congr rfl
              intro i _
              ring
      _ = (∑ i : Fin n, gradU i * (u i - x i)) -
          (∑ i : Fin n,
            (∑ r : Fin m, lam r * gradG r i) * (u i - x i)) := by
              rw [Finset.sum_sub_distrib]
      _ = _ := by rw [hprice]
  rw [hfirst]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- The exact `hoperator` identity required by the finite-time convergence
wrapper, for the paper's concrete Lagrangian and concatenated saddle state. -/
theorem concrete_operator_identity {n m : ℕ}
    (gradU : Fin n → ℝ) (gradG : Fin m → Fin n → ℝ)
    (gval : Fin m → ℝ)
    (x u : Fin n → ℝ) (lam v : Fin m → ℝ) :
    primalDerivative gradU gradG lam (u - x) -
      dualDerivative gval (v - lam) =
    dot (saddleOperator gradU gradG gval lam)
      (fun k => Fin.append x lam k - Fin.append u v k) := by
  have hp : primalDerivative gradU gradG lam (u - x) =
      dot gradU (fun i => u i - x i) -
        ∑ r : Fin m, lam r * dot (gradG r) (fun i => u i - x i) := by
    simp [primalDerivative, dotCLM_apply, Finset.sum_apply,
      smul_eq_mul, dot, Pi.sub_apply]
  have hd : dualDerivative gval (v - lam) =
      -(∑ r : Fin m, gval r * (v r - lam r)) := by
    simp [dualDerivative, dotCLM_apply, dot]
  rw [hp, hd, saddleOperator_dot_difference]
  ring

end IndirectMultipliers.ConcreteSaddleOperator
