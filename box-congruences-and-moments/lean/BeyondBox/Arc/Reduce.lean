module

public import BeyondBox.Arc.Short

/-!
# Multiplying a rational rotation by an arbitrary integer
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Size

namespace Arc

variable {r : ℚ} {d i j : ℕ} {a z t : ℤ}

variable {α u l : ℝ}

open Sieve

theorem denominators (r : ℚ) (hd : 0 < d) :
    (r*d).den ≤ r.den ∧ r.den ≤ (r*d).den*d := by
  have hh := Rat.mul_den_dvd r d
  rw [Rat.den_natCast,mul_one] at hh
  have he := Rat.mul_den_dvd (r*d) (d:ℚ)⁻¹
  rw [mul_inv_cancel_right₀ (by positivity),Rat.den_inv,Rat.num_natCast,
    ite_eq_right (by exact_mod_cast hd.ne'),Int.natAbs_natCast] at he
  exact ⟨Nat.le_of_dvd r.den_pos hh,Nat.le_of_dvd (Nat.mul_pos (r*d).den_pos hd) he⟩

theorem times (α u l : ℝ) (i d : ℕ) :
    inside α u l (d*i) ↔ inside (α*d) u l i := by
  unfold inside
  rw [Nat.cast_mul,mul_assoc]

theorem dilate (α u l : ℝ) (X : ℕ) (hd : 0 < d) :
    ((multiples (hits α u l X) d).card:ℝ) = count (α*d) u l (X/d) := by
  have he : multiples (hits α u l X) d = (hits (α*d) u l (X/d)).image (fun n => d*n) := by
    ext n
    simp only [multiples,hits,segmentN,mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨⟨hn,hx⟩,hp⟩,⟨m,rfl⟩⟩
      refine ⟨m,⟨⟨Nat.pos_of_mul_pos_left hn,?_⟩,(times _ _ _ _ _).mp hp⟩,rfl⟩
      rw [Nat.le_div_iff_mul_le hd,mul_comm]; exact hx
    rintro ⟨m,⟨⟨hm,hx⟩,hp⟩,rfl⟩
    rw [Nat.le_div_iff_mul_le hd,mul_comm] at hx
    exact ⟨⟨⟨Nat.mul_pos hd hm,hx⟩,(times _ _ _ _ _).mpr hp⟩,dvd_mul_right _ _⟩
  rw [he,card_image_of_injective _ (fun _ _ => Nat.eq_of_mul_eq_mul_left hd)]
  rfl

theorem exact_rotation (r : ℚ) : close (r:ℝ) r := by
  have hd := r.den_pos
  rw [close,Rat.cast_def,div_mul_cancel₀ _ (by positivity),sub_self,abs_zero]
  positivity

end Arc

end BeyondBox.Pairs
