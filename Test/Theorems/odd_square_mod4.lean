import Mathlib

theorem odd_square_mod4 (k : ℕ) : ((2 * k + 1) ^ 2) % 4 = 1 := by
  -- Factorization: (2k+1)^2 = 4 * (k*(k+1)) + 1
  have hfac : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by
    ring
  have hmul_mod : (4 * (k * (k + 1))) % 4 = 0 := by
    -- (a * b) % a = 0
    simpa using Nat.mul_mod_left 4 (k * (k + 1))
  have h1mod : 1 % 4 = 1 := by
    simpa using (Nat.mod_eq_of_lt (by decide : 1 < 4))
  calc
    ((2 * k + 1) ^ 2) % 4
        = (4 * (k * (k + 1)) + 1) % 4 := by simpa [hfac]
    _ = ((4 * (k * (k + 1))) % 4 + 1 % 4) % 4 := by
        simpa [Nat.add_mod]
    _ = ((0) + 1) % 4 := by simpa [hmul_mod, h1mod]
    _ = 1 := by
        simpa [Nat.mod_eq_of_lt (by decide : 1 < 4)]
