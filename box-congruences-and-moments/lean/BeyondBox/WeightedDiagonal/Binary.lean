module

public import BeyondBox.WeightedDiagonal.Lattice

/-!
# The short-coordinate divisor and its prime support
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open Filter Icosahedron SquareAlgebra
namespace Rational

variable {a M : ℕ} (L : Level a) {ε H : ℝ}

def base (x : Point 1) : ℤ × ℤ := (x 0,x 1)

def binary (b : ℤ × ℤ) := b.1 * J b.1 b.2

def support (M : ℕ) (b : ℤ × ℤ) : Finset (Place M) :=
  (binary b).natAbs.primeFactors.subtype _

theorem strip_small {C : ℝ} {m : ℕ} {r : ℤ}
    (hm : 0 < m) (hε : 0 < ε) (hε' : ε ≤ 1) (hH : 1 ≤ H) :
    ((strip C (ε/2*H) m r).card : ℝ) ≤ 2*H := by
  have hh : 0 < H := by linarith
  refine (strip_card hm (by positivity)).2.trans ?_
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hle : ε/2*H/m ≤ ε/2*H := div_le_self (by positivity) hm'
  nlinarith

theorem short_bound (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ H : ℝ in atTop, (((box L ε H).image base).card : ℝ) ≤ 8 * H^2 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H hH
  have hi : (box L ε H).image base ⊆ dStrip L ε H ×ˢ uStrip L ε H := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    obtain ⟨_,_,hd,hu,_⟩ := box_mem L hx
    exact mem_product.mpr ⟨hd,hu⟩
  refine (Nat.cast_le.mpr (card_le_card hi)).trans ?_
  rw [card_product,Nat.cast_mul]
  refine (mul_le_mul (strip_small (C := H) (r := L.d) L.pos hε hε' hH)
    (strip_small (C := 0) (r := L.u) L.pos hε hε' hH)
    (by positivity) (by positivity)).trans ?_
  nlinarith

theorem binary_bound (hε : ε ≤ 1) {x : Point 1} (hx : x ∈ box L ε H) :
    0 < binary (base x) ∧ (binary (base x) : ℝ) ≤ 70000 * H^5 := by
  obtain ⟨hH,hw,hd,hu,_⟩ := box_mem L hx
  obtain ⟨hd₁,hd₂,_⟩ := strip_range hd
  obtain ⟨hu₁,hu₂,_⟩ := strip_range hu
  have hp : 0 < H := by linarith
  have h₁ : (x 0 : ℝ) ≤ 2*H := by nlinarith
  have h₂ : (x 1 : ℝ) ≤ H := by nlinarith
  have h₃ : 0 < (x 0 : ℝ) := hp.trans_le hd₁
  have hi : 0 < ((binary (base x) : ℤ) : ℝ) := by
    simp only [binary,base,J,Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_ofNat]
    positivity
  refine ⟨by exact_mod_cast hi,?_⟩
  simp only [binary,base,J,Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_ofNat]
  calc
    _ ≤ 2*H * ((H^2 + 15*H*(2*H) + 25*(2*H)^2) *
      (H^2 + 15*H*(2*H) + 57*(2*H)^2)) := by gcongr
    _ = 67858 * H^5 := by ring
    _ ≤ _ := by gcongr; norm_num

theorem prod_support (b : ℤ × ℤ) (hb : 0 < binary b) :
    (∏ i ∈ support M b, (i.val : ℝ)) ≤ (binary b : ℝ) := by
  have h₁ : (∏ i ∈ support M b, i.val) ∣ (binary b).natAbs := by
    have he : (∏ i ∈ support M b, i.val) = ∏ p ∈ (support M b).image Subtype.val, p :=
      (prod_image (f := fun p : ℕ => p) Subtype.val_injective.injOn).symm
    rw [he]
    refine dvd_trans ?_ (Nat.prod_primeFactors_dvd _)
    apply prod_dvd_prod_of_subset
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact mem_subtype.mp hi
  have h₂ := Nat.le_of_dvd (Int.natAbs_pos.mpr hb.ne') h₁
  have h₃ : ((binary b).natAbs : ℝ) = (binary b : ℝ) := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg hb.le]
  rw [← h₃]
  exact_mod_cast h₂

theorem divisor_bound (hε : ε ≤ 1) :
    ∀ᶠ H : ℝ in atTop, ∀ b ∈ (box L ε H).image base,
      (∏ i ∈ support L.m b, (i.val : ℝ)) ≤ H^(6 : ℝ) := by
  filter_upwards [eventually_ge_atTop (70000 : ℝ)] with H hH b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  obtain ⟨hp,hb⟩ := binary_bound L hε hx
  refine (prod_support _ hp).trans (hb.trans ?_)
  rw [show (6 : ℝ) = ((5+1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ' H 5]
  exact mul_le_mul_of_nonneg_right hH (pow_nonneg (by linarith : 0 ≤ H) 5)

end Rational

end BeyondBox.WeightedDiagonal
