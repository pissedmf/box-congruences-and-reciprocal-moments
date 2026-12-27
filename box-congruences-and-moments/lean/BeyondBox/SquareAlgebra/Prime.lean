module

public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.ReduceModChar

/-!
# Prime certificate for the explicitly displayed remainder
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra.Example

private theorem factor_prime : Nat.Prime 2985947 := by
  apply lucas_primality 2985947 (2 : ZMod 2985947)
  · change (2 : ZMod 2985947) ^ 2985946 = 1
    reduce_mod_char
  intro q hq hd
  have he : 2985947 - 1 = 2 * 109 * 13697 := by decide
  rw [he, hq.dvd_mul, hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 109 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 13697 by norm_num)] at hd
  rcases hd with (rfl | rfl) | rfl
  · change (2 : ZMod 2985947) ^ 1492973 ≠ 1
    reduce_mod_char
    decide
  · change (2 : ZMod 2985947) ^ 27394 ≠ 1
    reduce_mod_char
    decide
  · change (2 : ZMod 2985947) ^ 218 ≠ 1
    reduce_mod_char
    decide

theorem large_prime : Nat.Prime 2585830103 := by
  apply lucas_primality 2585830103 (5 : ZMod 2585830103)
  · change (5 : ZMod 2585830103) ^ 2585830102 = 1
    reduce_mod_char
  intro q hq hd
  have he : 2585830103 - 1 = 2 * 433 * 2985947 := by decide
  rw [he, hq.dvd_mul, hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 433 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq factor_prime] at hd
  rcases hd with (rfl | rfl) | rfl
  · change (5 : ZMod 2585830103) ^ 1292915051 ≠ 1
    reduce_mod_char
    decide
  · change (5 : ZMod 2585830103) ^ 5971894 ≠ 1
    reduce_mod_char
    decide
  · change (5 : ZMod 2585830103) ^ 866 ≠ 1
    reduce_mod_char
    decide

def n : ℕ := 80160733193

theorem factorization : n = 31 * 2585830103 := by decide

theorem n_squarefree : Squarefree n := by
  rw [factorization, Nat.squarefree_mul_iff]
  exact ⟨by decide, (show Nat.Prime 31 by norm_num).squarefree, large_prime.squarefree⟩

end BeyondBox.SquareAlgebra.Example
