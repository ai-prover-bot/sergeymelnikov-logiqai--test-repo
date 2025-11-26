import Mathlib

theorem even_square_mod4 (k : ℕ) : ((2 * k) ^ 2) % 4 = 0 := by
  -- Rewrite (2*k)^2 as 4 * (k*k) and use divisibility
  have hmul : (2 * k) ^ 2 = 4 * (k * k) := by
    calc
      (2 * k) ^ 2 = (2 * k) * (2 * k) := by simpa [pow_two]
      _ = (2 * 2) * (k * k) := by
        simpa [mul_mul_mul_comm, mul_comm, mul_left_comm, mul_assoc]
      _ = 4 * (k * k) := by
        norm_num
  have hdiv : 4 ∣ (2 * k) ^ 2 := by
    exact ⟨k * k, hmul⟩
  exact Nat.mod_eq_zero_of_dvd hdiv
