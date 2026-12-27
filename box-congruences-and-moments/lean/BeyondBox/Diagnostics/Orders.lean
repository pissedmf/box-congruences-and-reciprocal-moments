module

public import BoxMoments.Arithmetic.Necessity

/-!
# Conductor obstructions for the combined comparison chapter
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.Diagnostics

variable {H p h : ℕ}

/-- All units among the H consecutive representatives starting with zero. -/
def support (H : ℕ) : Finset ℤ :=
  ((range H).filter (fun i => H.Coprime i)).image Nat.cast

theorem size_support (H : ℕ) : (support H).card = H.totient := by
  rw [support, card_image_of_injective _ (Nat.cast_injective (R:=ℤ)),Nat.totient_eq_card_coprime]

theorem is_unit [NeZero (H^3)] {x : ℤ} (hx : x ∈ support H) :
    IsUnit (x : ZMod (H^3)) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rw [Int.cast_natCast,ZMod.isUnit_iff_coprime]
  exact (mem_filter.mp hi).2.symm.pow_right _

theorem two_totient (hp : p.Prime) (hh : 0 < h) :
    p^h ≤ 2 * (p^h).totient := by
  rw [Nat.totient_prime_pow hp hh]
  have h₁ : p ≤ 2*(p-1) := by have := hp.two_le; omega
  calc
    _ = p^(h-1)*p := by rw [← pow_succ,Nat.sub_add_cancel hh]
    _ ≤ p^(h-1)*(2*(p-1)) := Nat.mul_le_mul_left _ h₁
    _ = _ := by ring

theorem small_conductor [NeZero (H^3)] (hH : 1 < H) :
    addOrderOf ((H:ZMod (H^3))^2) = H := by
  have hlt : H^2 < H^3 := pow_lt_pow_right₀ hH (by decide)
  have hd : H^2 ∣ H^3 := pow_dvd_pow H (by decide)
  rw [conductor, ← Nat.cast_pow,ZMod.val_natCast_of_lt hlt,Nat.gcd_eq_right hd,
    pow_succ,Nat.mul_div_cancel_left _ (by positivity)]

/-- Opposite orientations lose different prime components, so neither sign
maintains both full additive orders. -/
theorem incompatible :
    addOrderOf (1:ZMod 35) = 35 ∧ addOrderOf (6:ZMod 35) = 35 ∧
    addOrderOf (1+6:ZMod 35) = 5 ∧ addOrderOf (1-6:ZMod 35) = 7 := by
  simp only [conductor]
  decide

end BeyondBox.Diagnostics
