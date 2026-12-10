import IndirectMultipliers.Deterministic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Finite-alphabet portions of the manuscript's deterministic converse bounds.
-/

namespace IndirectMultipliers

/-- A map from `K+1` probes to a `K`-symbol alphabet has a collision. -/
theorem finite_alphabet_collision (K : ℕ) {Θ : Type*}
    (states : Fin (K + 1) → Θ) (A : Θ → Fin K) :
    ∃ i j : Fin (K + 1), i ≠ j ∧ A (states i) = A (states j) := by
  by_contra hn
  push_neg at hn
  have hinj : Function.Injective (fun i : Fin (K + 1) => A (states i)) := by
    intro i j hij
    by_contra hne
    exact (hn i j hne) hij
  have hcard := Fintype.card_le_of_injective
    (fun i : Fin (K + 1) => A (states i)) hinj
  have hbad : K + 1 ≤ K := by simpa only [Fintype.card_fin] using hcard
  omega

/-- Distinct points on the equally spaced `(K+1)`-point price grid are at
least one cell width apart. -/
theorem grid_separation (K : ℕ) (hK : 0 < K) (Q : ℝ) (hQ : 0 < Q)
    (i j : Fin (K + 1)) (hij : i ≠ j) :
    Q / (K : ℝ) ≤
      |(i.val : ℝ) * (Q / (K : ℝ)) -
        (j.val : ℝ) * (Q / (K : ℝ))| := by
  have hkreal : (0 : ℝ) < K := by exact_mod_cast hK
  have hd : 0 < Q / (K : ℝ) := div_pos hQ hkreal
  have hvals : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · have hstep : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    have hm := mul_le_mul_of_nonneg_right hstep (le_of_lt hd)
    have hsign : (i.val : ℝ) * (Q / (K : ℝ)) -
        (j.val : ℝ) * (Q / (K : ℝ)) ≤ 0 := by nlinarith
    rw [abs_of_nonpos hsign]
    nlinarith
  · exact False.elim (hvals heq)
  · have hstep : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hgt
    have hm := mul_le_mul_of_nonneg_right hstep (le_of_lt hd)
    have hsign : 0 ≤ (i.val : ℝ) * (Q / (K : ℝ)) -
        (j.val : ℝ) * (Q / (K : ℝ)) := by nlinarith
    rw [abs_of_nonneg hsign]
    nlinarith

theorem grid_mem_Icc (K : ℕ) (hK : 0 < K)
    (Q : ℝ) (hQ : 0 ≤ Q) (i : Fin (K + 1)) :
    (i.val : ℝ) * (Q / (K : ℝ)) ∈ Set.Icc (0 : ℝ) Q := by
  have hkreal : (0 : ℝ) < K := by exact_mod_cast hK
  constructor
  · positivity
  · have hi : i.val ≤ K := Nat.lt_succ_iff.mp i.isLt
    have hir : (i.val : ℝ) ≤ (K : ℝ) := by exact_mod_cast hi
    have hm := mul_le_mul_of_nonneg_right hir
      (div_nonneg hQ (le_of_lt hkreal))
    calc
      (i.val : ℝ) * (Q / (K : ℝ)) ≤
          (K : ℝ) * (Q / (K : ℝ)) := hm
      _ = Q := by field_simp

/-- Grid version of the global `K`-symbol lower bound. -/
theorem global_quantization_grid (K : ℕ) (hK : 0 < K)
    (Q : ℝ) (hQ : 0 < Q) {Θ : Type*}
    (states : Fin (K + 1) → Θ) (q : Θ → ℝ)
    (A : Θ → Fin K) (f : Fin K → ℝ) (e : ℝ)
    (hgrid : ∀ i, q (states i) = (i.val : ℝ) * (Q / (K : ℝ)))
    (he : ∀ θ, |f (A θ) - q θ| ≤ e) :
    Q / (2 * (K : ℝ)) ≤ e := by
  obtain ⟨i, j, hij, hA⟩ := finite_alphabet_collision K states A
  have hsep := grid_separation K hK Q hQ i j hij
  have hdiam := fiber_diameter_le_two_error A q f e he (states i) (states j) hA
  rw [hgrid i, hgrid j] at hdiam
  have hwidth : Q / (K : ℝ) ≤ 2 * e := le_trans hsep hdiam
  calc
    Q / (2 * (K : ℝ)) = (Q / (K : ℝ)) / 2 := by ring
    _ ≤ e := by linarith

/-- Corollary `cor:globalquant`: if the scalar price image contains `[0,Q]`,
any one-shot `K`-symbol encoder and decoder has uniform error at least
`Q/(2K)`. -/
theorem global_quantization_lower_bound (K : ℕ) (hK : 0 < K)
    (Q : ℝ) (hQ : 0 < Q) {Θ : Type*}
    (q : Θ → ℝ) (A : Θ → Fin K) (f : Fin K → ℝ) (e : ℝ)
    (hrange : ∀ t ∈ Set.Icc (0 : ℝ) Q, ∃ θ, q θ = t)
    (he : ∀ θ, |f (A θ) - q θ| ≤ e) :
    Q / (2 * (K : ℝ)) ≤ e := by
  classical
  have hkreal : (0 : ℝ) < K := by exact_mod_cast hK
  have hgridIcc (i : Fin (K + 1)) :
      (i.val : ℝ) * (Q / (K : ℝ)) ∈ Set.Icc (0 : ℝ) Q := by
    constructor
    · positivity
    · have hi : i.val ≤ K := Nat.lt_succ_iff.mp i.isLt
      have hir : (i.val : ℝ) ≤ (K : ℝ) := by exact_mod_cast hi
      have hm := mul_le_mul_of_nonneg_right hir
        (le_of_lt (div_pos hQ hkreal))
      calc
        (i.val : ℝ) * (Q / (K : ℝ)) ≤
            (K : ℝ) * (Q / (K : ℝ)) := hm
        _ = Q := by field_simp
  let witness (i : Fin (K + 1)) :=
    hrange ((i.val : ℝ) * (Q / (K : ℝ))) (hgridIcc i)
  let states : Fin (K + 1) → Θ := fun i => Classical.choose (witness i)
  have hgrid (i : Fin (K + 1)) :
      q (states i) = (i.val : ℝ) * (Q / (K : ℝ)) :=
    Classical.choose_spec (witness i)
  exact global_quantization_grid K hK Q hQ states q A f e hgrid he

/-- One independent local `K`-symbol encoder has a fiber with diameter at
least `W/K` on `[0,W]`. -/
theorem local_encoder_collision (K : ℕ) (hK : 0 < K)
    (W : ℝ) (hW : 0 ≤ W) (enc : ℝ → Fin K) :
    ∃ ab : ℝ × ℝ,
      ab.1 ∈ Set.Icc (0 : ℝ) W ∧ ab.2 ∈ Set.Icc (0 : ℝ) W ∧
      enc ab.1 = enc ab.2 ∧ W / (K : ℝ) ≤ ab.2 - ab.1 := by
  rcases hW.eq_or_lt with hzero | hpos
  · subst W
    refine ⟨(0, 0), ?_⟩
    simp
  · let grid : Fin (K + 1) → ℝ :=
      fun i => (i.val : ℝ) * (W / (K : ℝ))
    obtain ⟨i, j, hij, heq⟩ := finite_alphabet_collision K grid enc
    have hsep := grid_separation K hK W hpos i j hij
    have hi : grid i ∈ Set.Icc (0 : ℝ) W := grid_mem_Icc K hK W hW i
    have hj : grid j ∈ Set.Icc (0 : ℝ) W := grid_mem_Icc K hK W hW j
    rcases le_total (grid i) (grid j) with hle | hle
    · refine ⟨(grid i, grid j), hi, hj, heq, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hsep
      linarith
    · refine ⟨(grid j, grid i), hj, hi, heq.symm, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsep
      exact hsep

/-- The local part of Theorem `thm:localquant`: independent `Kᵣ`-symbol
encoders force error at least half the sum of their cell widths, even when the
aggregator can retain the complete tuple. -/
theorem local_quantization_component_bound (M : ℕ)
    (W : Fin M → ℝ) (hW : ∀ r, 0 ≤ W r)
    (Kr : Fin M → ℕ) (hKr : ∀ r, 0 < Kr r)
    (enc : ∀ r : Fin M, ℝ → Fin (Kr r))
    {Α : Type*} (agg : (∀ r : Fin M, Fin (Kr r)) → Α)
    (dec : Α → ℝ) (e : ℝ)
    (he : ∀ w : Fin M → ℝ,
      (∀ r, w r ∈ Set.Icc (0 : ℝ) (W r)) →
      |dec (agg (fun r => enc r (w r))) - (∑ r : Fin M, w r)| ≤ e) :
    (∑ r : Fin M, W r / (Kr r : ℝ)) / 2 ≤ e := by
  classical
  let hc (r : Fin M) := local_encoder_collision (Kr r) (hKr r)
    (W r) (hW r) (enc r)
  let pair : ∀ r : Fin M, ℝ × ℝ := fun r => Classical.choose (hc r)
  have hp (r : Fin M) :
      (pair r).1 ∈ Set.Icc (0 : ℝ) (W r) ∧
      (pair r).2 ∈ Set.Icc (0 : ℝ) (W r) ∧
      enc r (pair r).1 = enc r (pair r).2 ∧
      W r / (Kr r : ℝ) ≤ (pair r).2 - (pair r).1 :=
    Classical.choose_spec (hc r)
  let lo : Fin M → ℝ := fun r => (pair r).1
  let hi : Fin M → ℝ := fun r => (pair r).2
  have henc : (fun r : Fin M => enc r (lo r)) =
      (fun r : Fin M => enc r (hi r)) := by
    funext r
    exact (hp r).2.2.1
  have hA := congrArg agg henc
  have hsum : (∑ r : Fin M, W r / (Kr r : ℝ)) ≤
      ∑ r : Fin M, (hi r - lo r) := by
    apply Finset.sum_le_sum
    intro r _
    exact (hp r).2.2.2
  rw [Finset.sum_sub_distrib] at hsum
  have hlo := (abs_le.mp (he lo (fun r => (hp r).1))).2
  have hhi := (abs_le.mp (he hi (fun r => (hp r).2.1))).1
  rw [← hA] at hhi
  linarith

/-- Full lower-bound inequality in Theorem `thm:localquant` for a Cartesian
box of independent local price contributions and a `K`-symbol aggregate.
The theorem concerns arbitrary deterministic local encoders, aggregator and
decoder; no regularity or probabilistic independence is assumed. -/
theorem local_quantization_bound (M K : ℕ) (hK : 0 < K)
    (W : Fin M → ℝ) (hW : ∀ r, 0 ≤ W r)
    (Kr : Fin M → ℕ) (hKr : ∀ r, 0 < Kr r)
    (enc : ∀ r : Fin M, ℝ → Fin (Kr r))
    (agg : (∀ r : Fin M, Fin (Kr r)) → Fin K)
    (dec : Fin K → ℝ) (e : ℝ)
    (he : ∀ w : Fin M → ℝ,
      (∀ r, w r ∈ Set.Icc (0 : ℝ) (W r)) →
      |dec (agg (fun r => enc r (w r))) - (∑ r : Fin M, w r)| ≤ e) :
    max ((∑ r : Fin M, W r) / (2 * (K : ℝ)))
      ((∑ r : Fin M, W r / (Kr r : ℝ)) / 2) ≤ e := by
  have hlocal := local_quantization_component_bound M W hW Kr hKr enc agg dec e he
  let S : ℝ := ∑ r : Fin M, W r
  have hSnonneg : 0 ≤ S := Finset.sum_nonneg (fun r _ => hW r)
  have hglobal : S / (2 * (K : ℝ)) ≤ e := by
    by_cases hSzero : S = 0
    · have hwidthnonneg :
          0 ≤ ∑ r : Fin M, W r / (Kr r : ℝ) := by
        apply Finset.sum_nonneg
        intro r _
        exact div_nonneg (hW r) (Nat.cast_nonneg _)
      rw [hSzero]
      have hden : 0 < (2 * (K : ℝ)) := by positivity
      simp only [zero_div]
      linarith
    · have hSpos : 0 < S := lt_of_le_of_ne hSnonneg (Ne.symm hSzero)
      let states : Fin (K + 1) → (Fin M → ℝ) :=
        fun i r => (i.val : ℝ) * (W r / (K : ℝ))
      have hadmissible (i : Fin (K + 1)) (r : Fin M) :
          states i r ∈ Set.Icc (0 : ℝ) (W r) :=
        grid_mem_Icc K hK (W r) (hW r) i
      have hgrid (i : Fin (K + 1)) :
          (∑ r : Fin M, states i r) =
            (i.val : ℝ) * (S / (K : ℝ)) := by
        calc
          (∑ r : Fin M, states i r) =
              ∑ r : Fin M, ((i.val : ℝ) / (K : ℝ)) * W r := by
            apply Finset.sum_congr rfl
            intro r _
            dsimp [states]
            ring
          _ = ((i.val : ℝ) / (K : ℝ)) * S := by
            simp [S, Finset.mul_sum]
          _ = (i.val : ℝ) * (S / (K : ℝ)) := by ring
      have hgriderr (i : Fin (K + 1)) :
          |dec (agg (fun r => enc r (states i r))) -
            (∑ r : Fin M, states i r)| ≤ e :=
        he (states i) (hadmissible i)
      exact global_quantization_grid K hK S hSpos
        (fun i : Fin (K + 1) => i)
        (fun i => ∑ r : Fin M, states i r)
        (fun i => agg (fun r => enc r (states i r)))
        dec e hgrid hgriderr
  exact max_le hglobal hlocal

/-- Literal infimum/supremum form of the scalar minimax theorem, phrased in
terms of achievable uniform error budgets.  The outer infimum is over all
budgets admitted by some decoder; the inner supremum is over same-fiber price
differences.  This avoids an artificial real-valued supremum of an unbounded
decoder error set. -/
theorem minimax_error_budget_eq_fiber_radius {Θ Μ : Type*} [Nonempty Θ]
    (A : Θ → Μ) (q : Θ → ℝ)
    (hqa : BddBelow (Set.range q)) (hqb : BddAbove (Set.range q)) :
    sInf {e : ℝ | ∃ f : Μ → ℝ, ∀ θ, |f (A θ) - q θ| ≤ e} =
      (sSup {d : ℝ | ∃ θ θ', A θ = A θ' ∧ d = |q θ - q θ'|}) / 2 := by
  classical
  let D : Set ℝ := {d | ∃ θ θ', A θ = A θ' ∧ d = |q θ - q θ'|}
  let E : Set ℝ := {e | ∃ f : Μ → ℝ, ∀ θ, |f (A θ) - q θ| ≤ e}
  have hDnon : D.Nonempty := by
    let θ₀ : Θ := Classical.choice inferInstance
    refine ⟨0, θ₀, θ₀, rfl, ?_⟩
    simp
  have hDbdd : BddAbove D := by
    obtain ⟨l, hl⟩ := hqa
    obtain ⟨u, hu⟩ := hqb
    refine ⟨u - l, ?_⟩
    intro d hd
    obtain ⟨θ, θ', _, hdeq⟩ := hd
    have hlθ : l ≤ q θ := hl ⟨θ, rfl⟩
    have huθ : q θ ≤ u := hu ⟨θ, rfl⟩
    have hlθ' : l ≤ q θ' := hl ⟨θ', rfl⟩
    have huθ' : q θ' ≤ u := hu ⟨θ', rfl⟩
    rw [hdeq]
    apply abs_le.mpr
    constructor <;> linarith
  have hEmem (e : ℝ) : e ∈ E ↔ sSup D / 2 ≤ e := by
    change (∃ f : Μ → ℝ, ∀ θ, |f (A θ) - q θ| ≤ e) ↔ _
    rw [uniform_error_iff_fiber_diameter A q hqb e]
    constructor
    · intro hd
      have hsup : sSup D ≤ 2 * e := by
        apply csSup_le hDnon
        intro d hdin
        obtain ⟨θ, θ', hA, hdeq⟩ := hdin
        rw [hdeq]
        exact hd θ θ' hA
      linarith
    · intro h
      intro θ θ' hA
      have hdmem : |q θ - q θ'| ∈ D := ⟨θ, θ', hA, rfl⟩
      have hle := le_csSup hDbdd hdmem
      linarith
  have hEeq : E = Set.Ici (sSup D / 2) := by
    ext e
    exact hEmem e
  change sInf E = sSup D / 2
  rw [hEeq, csInf_Ici]

end IndirectMultipliers
