import IndirectMultipliers.ProductSlater
import IndirectMultipliers.StrongGrowth
import IndirectMultipliers.SaddleJensen

/-! Objective, feasibility, and distance consequences of the actual compact
restricted saddle gap. -/

namespace IndirectMultipliers.RestrictedFeasibility

open IndirectMultipliers
open IndirectMultipliers.SaddleJensen

def dualBox {m : ℕ} (B : ℝ) : Set (Fin m → ℝ) :=
  {v | ∀ r, 0 ≤ v r ∧ v r ≤ B}

theorem lagrangian_continuousOn_primal
    {E : Type*} [TopologicalSpace E] {m : ℕ}
    (X : Set E) (U : E → ℝ) (g : E → Fin m → ℝ)
    (lam : Fin m → ℝ)
    (hU : ContinuousOn U X)
    (hg : ∀ r, ContinuousOn (fun x => g x r) X) :
    ContinuousOn (fun x => lagrangian U g x lam) X := by
  have hterm (r : Fin m) :
      ContinuousOn (fun x => lam r * g x r) X :=
    continuousOn_const.mul (hg r)
  have hsum (s : Finset (Fin m)) :
      ContinuousOn (fun x => s.sum (fun r => lam r * g x r)) X := by
    induction s using Finset.induction_on with
    | empty => simpa using (continuousOn_const :
        ContinuousOn (fun _ : E => (0 : ℝ)) X)
    | @insert r s hr ih =>
        simpa [Finset.sum_insert hr] using (hterm r).add ih
  simpa [lagrangian] using hU.sub (hsum Finset.univ)

theorem restricted_gap_lower_bound
    {E : Type*} [TopologicalSpace E] {m : ℕ}
    (X : Set E) (hcompact : IsCompact X)
    (U : E → ℝ) (g : E → Fin m → ℝ)
    (hU : ContinuousOn U X)
    (hg : ∀ r, ContinuousOn (fun x => g x r) X)
    (x xstar : E) (hxstar : xstar ∈ X)
    (hfeasstar : ∀ r, g xstar r ≤ 0)
    (lam : Fin m → ℝ) (hlam : ∀ r, 0 ≤ lam r)
    (B : ℝ) (hB : 0 ≤ B) :
    U xstar - U x + B * violationSum (g x) ≤
      SaddleJensen.restrictedGap X (dualBox B) (lagrangian U g)
        x lam := by
  let supValues : Set ℝ :=
    {v | ∃ u ∈ X, v = lagrangian U g u lam}
  let infValues : Set ℝ :=
    {v | ∃ w ∈ dualBox B, v = lagrangian U g x w}
  obtain ⟨umax, humax, hmax⟩ :=
    hcompact.exists_isMaxOn ⟨xstar, hxstar⟩
      (lagrangian_continuousOn_primal X U g lam hU hg)
  have hsupBdd : BddAbove supValues := by
    refine ⟨lagrangian U g umax lam, ?_⟩
    rintro v ⟨u, hu, rfl⟩
    exact hmax hu
  have hsup : lagrangian U g xstar lam ≤ sSup supValues :=
    le_csSup hsupBdd ⟨xstar, hxstar, rfl⟩
  have hsumstar : (∑ r : Fin m, lam r * g xstar r) ≤ 0 := by
    apply Finset.sum_nonpos
    intro r hr
    exact mul_nonpos_of_nonneg_of_nonpos (hlam r) (hfeasstar r)
  have hLstar : U xstar ≤ lagrangian U g xstar lam := by
    unfold lagrangian
    linarith
  have hlow (w : Fin m → ℝ) (hw : w ∈ dualBox B) :
      U x - B * violationSum (g x) ≤ lagrangian U g x w := by
    have hprice := box_dual_cost_le_penalty (g x) w B hw
    unfold lagrangian
    linarith
  obtain ⟨wpen, hwpen, hpen⟩ :=
    box_dual_cost_attains_penalty (g x) B hB
  have hwpen' : wpen ∈ dualBox B := hwpen
  have hpenval : lagrangian U g x wpen =
      U x - B * violationSum (g x) := by
    unfold lagrangian
    rw [hpen]
  have hinfBdd : BddBelow infValues := by
    refine ⟨U x - B * violationSum (g x), ?_⟩
    rintro v ⟨w, hw, rfl⟩
    exact hlow w hw
  have hinfNonempty : infValues.Nonempty :=
    ⟨lagrangian U g x wpen, wpen, hwpen', rfl⟩
  have hinf : sInf infValues = U x - B * violationSum (g x) := by
    apply le_antisymm
    · exact csInf_le hinfBdd ⟨wpen, hwpen', hpenval.symm⟩
    · exact le_csInf hinfNonempty (by
        rintro v ⟨w, hw, rfl⟩
        exact hlow w hw)
  change U xstar - U x + B * violationSum (g x) ≤
    sSup supValues - sInf infValues
  rw [hinf]
  linarith

/-- All three conclusions of the feasibility corollary for the same compact
restricted gap used in the convergence theorem. The saddle and Slater cap
premises are supplied by `SlaterDuality.exists_saddle_in_restricted_box`. -/
theorem objective_feasibility_distance_from_restricted_gap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (X : Set E) (hcompact : IsCompact X)
    (U : E → ℝ) (g : E → Fin m → ℝ)
    (hUcont : ContinuousOn U X)
    (hgcont : ∀ r, ContinuousOn (fun x => g x r) X)
    (x : E) (hx : x ∈ X)
    (xstar : E) (hxstar : xstar ∈ X)
    (hfeasstar : ∀ r, g xstar r ≤ 0)
    (lam lamstar : Fin m → ℝ)
    (hlam : ∀ r, 0 ≤ lam r)
    (C B : ℝ) (hBnonneg : 0 ≤ B) (hcap : C < B)
    (hlamstar : ∀ r, 0 ≤ lamstar r ∧ lamstar r ≤ C)
    (hsaddle : ∀ u ∈ X, lagrangian U g u lamstar ≤ U xstar)
    (hstar_eq : lagrangian U g xstar lamstar = U xstar)
    (mu : ℝ) (hmu : 0 < mu)
    (hUstrong : StrongConcaveOn X mu U)
    (hgconv : ∀ r, ConvexOn ℝ X (fun y => g y r)) :
    let gap := SaddleJensen.restrictedGap X (dualBox B)
      (lagrangian U g) x lam
    U xstar - U x ≤ gap ∧
      violationSum (g x) ≤ gap / (B - C) ∧
      ‖x - xstar‖ ^ 2 ≤ 2 * gap / mu := by
  dsimp
  let gap := SaddleJensen.restrictedGap X (dualBox B)
    (lagrangian U g) x lam
  have hgap : U xstar - U x + B * violationSum (g x) ≤ gap :=
    restricted_gap_lower_bound X hcompact U g hUcont hgcont
      x xstar hxstar hfeasstar lam hlam B hBnonneg
  have hpriceC := box_dual_cost_le_penalty (g x) lamstar C hlamstar
  have hduality : -(C * violationSum (g x)) ≤ U xstar - U x := by
    have hs := hsaddle x hx
    unfold lagrangian at hs
    linarith
  have hboxB (r : Fin m) : 0 ≤ lamstar r ∧ lamstar r ≤ B :=
    ⟨(hlamstar r).1, (hlamstar r).2.trans (le_of_lt hcap)⟩
  have hpriceB := box_dual_cost_le_penalty (g x) lamstar B hboxB
  have hLx : U x - B * violationSum (g x) ≤
      lagrangian U g x lamstar := by
    unfold lagrangian
    linarith
  have hstrong : mu * ‖x - xstar‖ ^ 2 / 2 ≤
      lagrangian U g xstar lamstar - lagrangian U g x lamstar :=
    StrongGrowth.saddle_quadratic_growth X U g lamstar mu hUstrong
      hgconv (fun r => (hlamstar r).1) xstar hxstar
      (fun u hu => by rw [hstar_eq]; exact hsaddle u hu) x hx
  have hdom : lagrangian U g xstar lamstar -
      lagrangian U g x lamstar ≤ gap := by
    rw [hstar_eq]
    linarith
  exact ⟨objective_deficit_from_gap B (violationSum (g x)) gap
      (U xstar - U x) hBnonneg (violationSum_nonneg (g x)) hgap,
    feasibility_from_gap B C (violationSum (g x)) gap
      (U xstar - U x) hcap hgap hduality,
    distance_from_gap mu gap (‖x - xstar‖ ^ 2) hmu
      (hstrong.trans hdom)⟩

end IndirectMultipliers.RestrictedFeasibility
