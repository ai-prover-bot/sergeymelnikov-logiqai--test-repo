import Mathlib
import Test.Theorems.even_square_mod4
import Test.Theorems.odd_square_mod4

theorem square_mod (n : ℕ) : (n ^ 2) % 4 = 0 ∨ (n ^ 2) % 4 = 1 := by
  rcases Nat.even_or_odd n with hEven | hOdd
  · rcases hEven with ⟨k, hk⟩
    exact Or.inl (by simpa [hk, two_mul] using even_square_mod4 k)
  · rcases hOdd with ⟨k, hk⟩
    exact Or.inr (by simpa [hk, two_mul] using odd_square_mod4 k)
