module

public import BeyondBox.StructuredEnergy.Base
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Int.Interval

/-!
# Proper Gaussian progressions and lifts of nonzero differences
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

variable {p H : ℕ}

def reduce (τ : ZMod p) (z : ℤ × ℤ) : ZMod p := z.1 + τ * z.2

def box (H : ℕ) : Finset (ℤ × ℤ) := Icc 1 (H:ℤ) ×ˢ Icc 1 (H:ℤ)

def progression (τ : ZMod p) (H : ℕ) : Finset (ZMod p) := (box H).image (reduce τ)

/-- One canonical generator per nonzero Gaussian ideal inside the radial cutoff. -/
def quarter (H : ℕ) : Finset (ℤ × ℤ) :=
  Icc 1 (2 * (H:ℤ)) ×ˢ Icc 0 (2 * (H:ℤ))

def sizeSq (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + z.2 ^ 2

def liftValue (τ : ZMod p) (z : (ℤ × ℤ) × ℕ) : ZMod p := τ ^ z.2 * reduce τ z.1

theorem box_card (H : ℕ) : (box H).card = H ^ 2 := by
  simp [box, Int.card_Icc, sq]

theorem quarter_card (hH : 0 < H) : (quarter H).card ≤ 6 * H ^ 2 := by
  rw [quarter, card_product, Int.card_Icc, Int.card_Icc]
  have h₁ : (2 * (H:ℤ) + 1 - 1).toNat = 2 * H := by omega
  have h₂ : (2 * (H:ℤ) + 1 - 0).toNat ≤ 3 * H := by omega
  rw [h₁]
  rw [show 6 * H ^ 2 = (2 * H) * (3 * H) by ring]
  exact Nat.mul_le_mul_left _ h₂

variable {τ : ZMod p}

theorem reduce_diff (z w : ℤ × ℤ) :
    reduce τ (z.1 - w.1, z.2 - w.2) = reduce τ z - reduce τ w := by
  simp [reduce]
  ring

private theorem gap_bound {x y : ℤ} (hx : x ∈ Icc 1 (H:ℤ)) (hy : y ∈ Icc 1 (H:ℤ)) :
    (x - y)^2 ≤ ((H:ℤ) - 1)^2 := by
  obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_Icc.mp hy
  nlinarith [mul_nonneg (show 0 ≤ H - (1:ℤ) - (x - y) by omega)
    (show 0 ≤ H - (1:ℤ) + (x - y) by omega)]

theorem progression_card (hτ : τ ^ 2 = -1) (hH : 0 < H) (hp : H ^ 4 ≤ p) :
    (progression τ H).card = H ^ 2 := by
  rw [progression, ← box_card]
  apply card_image_of_injOn
  intro z hz w hw he
  let a := z.1 - w.1
  let b := z.2 - w.2
  have hz' := mem_product.mp hz
  have hw' := mem_product.mp hw
  have ha : a ^ 2 ≤ ((H:ℤ) - 1)^2 := gap_bound hz'.1 hw'.1
  have hb : b ^ 2 ≤ ((H:ℤ) - 1)^2 := gap_bound hz'.2 hw'.2
  have he' : (a : ZMod p) + τ * b = 0 := (reduce_diff z w).trans (sub_eq_zero.mpr he)
  have hd : (p:ℤ) ∣ a ^ 2 + b ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    calc
      _ = ((a:ZMod p) + τ*b) * (a - τ*b) := by
        rw [← sq_sub_sq, mul_pow, hτ]
        ring
      _ = _ := by rw [he',zero_mul]
  have h₁ : (H:ℤ)^4 ≤ p := by exact_mod_cast hp
  have h₂ : 1 ≤ (H:ℤ) := by omega
  have h₃ : 2 * ((H:ℤ)-1)^2 < (H:ℤ)^4 := by
    nlinarith [sq_nonneg ((H:ℤ)^2-1)]
  have hs := Int.eq_zero_of_dvd_of_nonneg_of_lt (by positivity)
    (show a ^ 2 + b ^ 2 < (p:ℤ) by linarith) hd
  apply Prod.ext
  · apply sub_eq_zero.mp
    change a = 0
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg b])
  · apply sub_eq_zero.mp
    change b = 0
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a])

theorem progression_sum (τ : ZMod p) (H : ℕ) :
    (progression τ H + progression τ H).card ≤ 4 * H ^ 2 := by
  have hs : progression τ H + progression τ H ⊆ progression τ (2 * H) := by
    intro u hu
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨(z.1+w.1,z.2+w.2),?_,?_⟩
    · simp only [box, mem_product, mem_Icc] at hz hw ⊢
      omega
    · simp [reduce]
      ring
  apply (card_le_card hs).trans
  apply card_image_le.trans
  rw [box_card]
  exact le_of_eq (by ring)

end BeyondBox.StructuredEnergy
