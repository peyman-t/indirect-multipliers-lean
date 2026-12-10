import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Algebraic claims from the TCNS draft

These statements formalize the elementary composition identities used in the
manuscript. The bounds on the arguments of `orProbability` are not needed for
the polynomial identity; they matter when it is interpreted as a probability.
-/

namespace IndirectMultipliers

def orProbability (p q : ℝ) : ℝ := p + q - p * q

theorem one_sub_orProbability (p q : ℝ) :
    1 - orProbability p q = (1 - p) * (1 - q) := by
  unfold orProbability
  ring

theorem neg_log_orProbability (p q : ℝ) (hp : p < 1) (hq : q < 1) :
    -Real.log (1 - orProbability p q) =
      -Real.log (1 - p) + -Real.log (1 - q) := by
  rw [one_sub_orProbability]
  have hp0 : 1 - p ≠ 0 := by linarith
  have hq0 : 1 - q ≠ 0 := by linarith
  rw [Real.log_mul hp0 hq0]
  ring

def orList : List ℝ → ℝ
  | [] => 0
  | p :: ps => orProbability p (orList ps)

theorem one_sub_orList (ps : List ℝ) :
    1 - orList ps = (ps.map (fun p => 1 - p)).prod := by
  induction ps with
  | nil => simp [orList]
  | cons p ps ih =>
      rw [orList, one_sub_orProbability, ih]
      simp

theorem idempotent_hom_zero {S : Type*} (op : S → S → S) (f : S → ℝ)
    (hidem : ∀ a, op a a = a)
    (hadd : ∀ a b, f (op a b) = f a + f b) (a : S) : f a = 0 := by
  have h := hadd a a
  rw [hidem a] at h
  linarith

def satAdd (L a b : ℕ) : ℕ := min L (a + b)

theorem satAdd_clip (L a b : ℕ) :
    min L (min L a + min L b) = min L (a + b) := by
  omega

theorem satAdd_assoc (L a b c : ℕ) :
    satAdd L (satAdd L a b) c = satAdd L a (satAdd L b c) := by
  unfold satAdd
  omega

theorem satAdd_comm (L a b : ℕ) : satAdd L a b = satAdd L b a := by
  simp [satAdd, Nat.add_comm]

theorem satAdd_zero_left (L a : ℕ) (ha : a ≤ L) : satAdd L 0 a = a := by
  simp [satAdd, Nat.min_eq_right ha]

theorem satAdd_zero_right (L a : ℕ) (ha : a ≤ L) : satAdd L a 0 = a := by
  simp [satAdd, Nat.min_eq_right ha]

theorem satAdd_le (L a b : ℕ) : satAdd L a b ≤ L := by
  exact min_le_left _ _

abbrev SaturatedCount (L : ℕ) := {n : ℕ // n ≤ L}

def satZero (L : ℕ) : SaturatedCount L := ⟨0, Nat.zero_le L⟩

def satOp (L : ℕ) (a b : SaturatedCount L) : SaturatedCount L :=
  ⟨satAdd L a.val b.val, satAdd_le L a.val b.val⟩

theorem satOp_assoc (L : ℕ) (a b c : SaturatedCount L) :
    satOp L (satOp L a b) c = satOp L a (satOp L b c) := by
  apply Subtype.ext
  exact satAdd_assoc L a.val b.val c.val

theorem satOp_comm (L : ℕ) (a b : SaturatedCount L) :
    satOp L a b = satOp L b a := by
  apply Subtype.ext
  exact satAdd_comm L a.val b.val

theorem satOp_zero_left (L : ℕ) (a : SaturatedCount L) :
    satOp L (satZero L) a = a := by
  apply Subtype.ext
  exact satAdd_zero_left L a.val a.property

theorem satOp_zero_right (L : ℕ) (a : SaturatedCount L) :
    satOp L a (satZero L) = a := by
  apply Subtype.ext
  exact satAdd_zero_right L a.val a.property

end IndirectMultipliers
