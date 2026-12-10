import IndirectMultipliers.Optimization
import Mathlib.Algebra.BigOperators.Group.List.Defs

/-! Finite aggregation and static dual-price reparameterization from the
compositional representation discussion. -/

namespace IndirectMultipliers.PriceRepresentation

theorem decode_list_product {S : Type*} [CommMonoid S]
    (f : S → ℝ) (hunit : f 1 = 0)
    (hadd : ∀ a b, f (a * b) = f a + f b) (xs : List S) :
    f xs.prod = (xs.map f).sum := by
  induction xs with
  | nil => simpa using hunit
  | cons x xs ih =>
      simp [List.prod_cons, hadd, ih]

theorem decode_permutation {S : Type*} [CommMonoid S]
    (f : S → ℝ) (hunit : f 1 = 0)
    (hadd : ∀ a b, f (a * b) = f a + f b)
    {xs ys : List S} (hperm : xs.Perm ys) :
    f xs.prod = f ys.prod := by
  rw [decode_list_product f hunit hadd xs,
    decode_list_product f hunit hadd ys]
  exact (hperm.map f).sum_eq

/-- A surjective nonnegative price representation can encode every finite
dual-price vector, including exact zero coordinates. -/
theorem lift_nonnegative_dual_vector {S : Type*} {m : ℕ}
    (f : S → ℝ) (hsurj : ∀ y : ℝ, 0 ≤ y → ∃ p, f p = y)
    (lam : Fin m → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    ∃ p : Fin m → S, ∀ i, f (p i) = lam i := by
  classical
  let h (i : Fin m) : ∃ p, f p = lam i := hsurj (lam i) (hlam i)
  exact ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩

theorem price_vector_exact {S : Type*} {m : ℕ}
    (f : S → ℝ) (p : Fin m → S) (lam : Fin m → ℝ)
    (hrep : ∀ i, f (p i) = lam i) (a : Fin m → ℝ) :
    (∑ i, f (p i) * a i) = ∑ i, lam i * a i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [hrep i]

end IndirectMultipliers.PriceRepresentation
