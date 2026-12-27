module

public import BeyondBox.TwistLogTest.Samples
public import BeyondBox.TwistLogTest.Square

/-!
# Integer box dimensions and the number of vectors per assignment
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLogTest

lemma width_box {W U m : ℕ} (hW : 0 < W) (hm : 0 < m)
    (hu : 104000000*W*m^4 ≤ U) :
    Box W (side U m) (side U m / m^2) m ∧
      (U:ℝ)^2 / 16 * wt m ≤ (side U m:ℝ) * (↑(side U m / m^2):ℝ) / 2 := by
  let H := side U m
  let J := H / m^2
  have hH : 104000000*W*m^4 ≤ H := hu.trans (side_bounds hm U).1
  have hh : 0 < H := lt_of_lt_of_le (by positivity) hH
  have h1 : m^2 ≤ H := by
    refine (Nat.le_of_dvd (by positivity : 0 < 104000000*W*m^4) ?_).trans hH
    exact dvd_mul_of_dvd_right (pow_dvd_pow m (by decide : 2 ≤ 4)) _
  have hj : 0 < J := Nat.div_pos h1 (pow_pos hm 2)
  have h2 : H ≤ 2*m^2*J := by
    have h0 := Nat.lt_div_mul_add (a := H) (pow_pos hm 2)
    have h3 := Nat.le_mul_of_pos_right (m^2) hj
    change H < J*m^2 + m^2 at h0
    linarith
  constructor
  · refine ⟨hW,hh,hj,hm,Nat.mul_div_le _ _, ?_⟩
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (2*m^2)^2)
    calc
      _ = (104000000*W*m^4)*H := by ring
      _ ≤ H^2 := (Nat.mul_le_mul_right H hH).trans_eq (by ring)
      _ ≤ (2*m^2*J)^2 := Nat.pow_le_pow_left h2 2
      _ = _ := by rw [mul_pow (2*m^2) J]
  · have h4 : U^2 ≤ 8*m*H*J := by
      refine Nat.le_of_mul_le_mul_left ?_ hm
      calc
        _ ≤ 4*H^2 := (Nat.mul_comm m _).le.trans (side_bounds hm U).2.2
        _ = 4*H*H := by ring
        _ ≤ 4*H*(2*m^2*J) := Nat.mul_le_mul_left _ h2
        _ = _ := by ring
    have h4' : (U:ℝ)^2 ≤ 8*m*H*J := by exact_mod_cast h4
    change (U:ℝ)^2 / 16 * wt m ≤ (H:ℝ) * J / 2
    rw [wt]
    field_simp
    linarith

lemma cells_lower {W U Y : ℕ} {v : Quad} (hW : SmallMod W) (hv : Pack W Y v)
    (hu : 104000000 * W * modulus v ^ 4 ≤ U) :
    (U:ℝ)^2 / 16 * wt (modulus v) ≤ (cells W U v).card := by
  let m := modulus v
  let H := side U m
  let J := H / m^2
  obtain ⟨h,hle⟩ := width_box hW.pos hv.pos hu
  obtain ⟨r,hr⟩ := exists_grid hW hv H
  let f : Vec → Vec := fun x => (row W H x.1, col W H m r x.1 x.2)
  refine (hle.trans (viable_count hW hv h hr)).trans (Nat.cast_le.mpr ?_)
  apply card_le_card_of_injOn f
  · intro x hx
    obtain ⟨hx',hs⟩ := mem_filter.mp hx
    obtain ⟨hi,hj,hp⟩ := grid_point hr hx'
    have hi' := h.row_range hi
    have hj' := h.col_range (i := x.1) hr hj
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hi'.2⟩,
      mem_Icc.mpr ⟨Nat.zero_le _,hj'.2⟩⟩, hi',hj',hp,hr.assigned _ _,hs⟩
  · rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ he
    have he1 : 1+W*H+W*i = 1+W*H+W*i' := congrArg Prod.fst he
    have he2 : col W H m r i j = col W H m r i' j' := congrArg Prod.snd he
    have hi : i = i' := mul_left_cancel₀ hW.pos.ne' (Nat.add_left_cancel he1)
    subst i'
    have hm : 0 < W*m^2 := Nat.mul_pos hW.pos (pow_pos hv.pos _)
    have hj : j = j' := mul_left_cancel₀ hm.ne' (Nat.add_left_cancel he2)
    rw [hj]

theorem samples_lower {W U : ℕ} (hW : SmallMod W) (y : ℕ)
    (hU : 104000000 * W * ((W*y)^4)^4 ≤ U) :
    (U:ℝ)^2 / 16 * (Real.log (y+1 : ℕ) / (2*W))^4 ≤ (samples W U (W*y)).card := by
  refine (mul_le_mul_of_nonneg_left (packs_mass hW) (by positivity : 0 ≤ (U:ℝ)^2/16)).trans ?_
  rw [samples,card_bundle_real,Finset.mul_sum]
  refine sum_le_sum fun v hv => ?_
  have h := pack_properties hv
  apply cells_lower hW h
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.bound 4)).trans hU

end BeyondBox.TwistLogTest
