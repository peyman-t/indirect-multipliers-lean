import IndirectMultipliers.ProbeDrift
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp

/-!
A sequential binary probe process under one probability law. The law may be a
regular conditional law after fixing the history at the beginning of an
iteration. The hazard at step `j` is conditioned only on survival through the
first `j` marks, as in the manuscript.
-/

namespace IndirectMultipliers.ProbeProcess

open MeasureTheory
open IndirectMultipliers

variable {Ω : Type*}

/-- The event that the first `k` sequential probes all mark. -/
def prefixMarks (mark : ℕ → Ω → Bool) : ℕ → Set Ω
  | 0 => Set.univ
  | k + 1 => prefixMarks mark k ∩ {ω | mark k ω = true}

@[simp] theorem prefixMarks_zero (mark : ℕ → Ω → Bool) :
    prefixMarks mark 0 = Set.univ := rfl

@[simp] theorem prefixMarks_succ (mark : ℕ → Ω → Bool) (k : ℕ) :
    prefixMarks mark (k + 1) =
      prefixMarks mark k ∩ {ω | mark k ω = true} := rfl

theorem prefixMarks_succ_subset (mark : ℕ → Ω → Bool) (k : ℕ) :
    prefixMarks mark (k + 1) ⊆ prefixMarks mark k := by
  rw [prefixMarks_succ]
  exact Set.inter_subset_left

theorem prefixMarks_antitone (mark : ℕ → Ω → Bool) {j k : ℕ}
    (hjk : j ≤ k) : prefixMarks mark k ⊆ prefixMarks mark j := by
  induction k with
  | zero =>
      have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
      subst j
      exact Set.Subset.rfl
  | succ k ih =>
      rcases Nat.lt_or_eq_of_le hjk with hlt | heq
      · exact (prefixMarks_succ_subset mark k).trans (ih (Nat.le_of_lt_succ hlt))
      · subst j
        exact Set.Subset.rfl

theorem prefixMarks_measurable [MeasurableSpace Ω] (mark : ℕ → Ω → Bool)
    (hmark : ∀ j, Measurable (mark j)) (k : ℕ) :
    MeasurableSet (prefixMarks mark k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [prefixMarks_succ]
      exact ih.inter ((measurableSet_singleton true).preimage (hmark k))

/-- Conditional mark probability when the survival event has positive mass.
The ratio is assigned Lean's harmless value zero when survival has zero mass;
the hypothesis using this definition is imposed only for positive mass. -/
noncomputable def conditionalMarkProbability [MeasurableSpace Ω] (μ : Measure Ω)
    (mark : ℕ → Ω → Bool) (k : ℕ) : ℝ :=
  μ.real (prefixMarks mark (k + 1)) / μ.real (prefixMarks mark k)

/-- The sequential conditional-hazard model implies the exact survival product.
At a zero-probability prefix, the next prefix also has zero mass, so no
conditional hazard needs to be specified there. -/
theorem prefix_probability_eq_survival [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (mark : ℕ → Ω → Bool) (p : ℕ → ℝ)
    (hcond : ∀ k, 0 < μ.real (prefixMarks mark k) →
      conditionalMarkProbability μ mark k = p k) (k : ℕ) :
    μ.real (prefixMarks mark k) = survival p k := by
  induction k with
  | zero => simp [survival]
  | succ k ih =>
      have hparent : 0 ≤ μ.real (prefixMarks mark k) := measureReal_nonneg
      by_cases hpos : 0 < μ.real (prefixMarks mark k)
      · have hratio := hcond k hpos
        unfold conditionalMarkProbability at hratio
        have hrec : μ.real (prefixMarks mark (k + 1)) =
            p k * μ.real (prefixMarks mark k) :=
          (div_eq_iff (ne_of_gt hpos)).mp hratio
        rw [hrec, ih]
        simp [survival, Finset.prod_range_succ, mul_comm]
      · have hz : μ.real (prefixMarks mark k) = 0 :=
          le_antisymm (le_of_not_gt hpos) hparent
        have hchild : μ.real (prefixMarks mark (k + 1)) = 0 := by
          apply le_antisymm _ measureReal_nonneg
          exact (measureReal_mono (prefixMarks_succ_subset mark k)).trans hz.le
        rw [hchild]
        have hs : survival p k = 0 := ih.symm.trans hz
        calc
          0 = survival p k * p k := by rw [hs]; ring
          _ = survival p (k + 1) := by simp [survival, Finset.prod_range_succ]

end IndirectMultipliers.ProbeProcess
