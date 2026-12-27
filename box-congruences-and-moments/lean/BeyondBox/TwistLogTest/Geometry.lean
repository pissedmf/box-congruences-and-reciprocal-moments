module

public import BeyondBox.TwistLogTest.Samples
public import BeyondBox.TwistLogTest.Factors

/-!
# Geometry of the primitive vectors and their rational points
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLogTest

theorem control {W U Y : ℕ} {s : Seed} (hW : SmallMod W) (hU : 0 < U)
    (hs : s ∈ samples W U Y) : Controlled W U s := by
  obtain ⟨hv,hc⟩ := sample_mem hs
  let m := modulus s.1
  let H := side U m
  let u := s.2.1
  let b := s.2.2
  let a := 12*u+2*b
  have hm : 0 < m := hv.pos
  obtain ⟨h0,h1,h2⟩ := side_bounds hm U
  have hw2 := Nat.le_of_dvd hW.pos (hW.dvd (by decide : 0 < 2) (by decide))
  have hw : H ≤ W*H := Nat.le_mul_of_pos_left H hW.pos
  have hu : W*H ≤ u ∧ u ≤ 2*W*H := hc.row_range
  have hb : W*H ≤ b ∧ b ≤ 2*W*H := hc.col_range
  have hH : 0 < H := hU.trans_le h0
  have hwh := Nat.mul_pos hW.pos hH
  have hb0 := hwh.trans_le hb.1
  have hcone : 3*b < a := by unfold a; linarith [hu.1,hb.2]
  have hhigh : a+b ≤ 32*W*H := by unfold a; linarith [hu.2,hb.2]
  have hcop : (12 : ℕ).Coprime b := by
    apply Nat.coprime_of_dvd
    intro p hp hp12 hpb
    have hd := (hc.primitive.colOne.dvd_iff
      (hp12.trans (hW.dvd (by decide) (by decide)))).mp hpb
    exact hp.ne_one (Nat.dvd_one.mp hd)
  have hcop' : a.Coprime b :=
    (Nat.coprime_add_mul_right_left _ _ _).mpr (hcop.mul_left hc.primitive.cop)
  have hrel : quartic (vector s) = m^2 * twist s := factor_twist hc.assigned
  refine ⟨⟨hb0,hcone,hcop'⟩, ?_, ?_, hc.primitive.sf_quotient hW hc.assigned hc.exact_parts,
    ?_, ?_, hrel⟩
  · change U ≤ a
    exact h0.trans (hw.trans (hb.1.trans (by omega)))
  · exact (Nat.le_add_right a b).trans hhigh
  · refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hm 2)
    rw [← hrel,quartic_eval]
    have h2' : U^2*m ≤ b^2 := by
      have h3 : 2*H ≤ b := (Nat.mul_le_mul_right H hw2).trans hb.1
      exact h2.trans ((show 4*H^2 = (2*H)^2 by ring).le.trans (Nat.pow_le_pow_left h3 2))
    calc
      _ = (U^2*m)^2 := by ring
      _ ≤ (b^2)^2 := Nat.pow_le_pow_left h2' 2
      _ = 1 * (b*b*b*b) := by ring
      _ ≤ _ := by
        change _ ≤ 6*(b*(b+4*u)*(b+6*u)*(b+12*u))
        exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul le_rfl (Nat.le_add_right _ _)) (Nat.le_add_right _ _))
          (Nat.le_add_right _ _))
  · refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hm 2)
    rw [← hrel]
    have ha : a ≤ 32*W*H := (Nat.le_add_right a b).trans hhigh
    have hbb : b ≤ 32*W*H := (Nat.le_add_left b a).trans hhigh
    calc
      _ ≤ 32*W*H*(32*W*H)*(32*W*H)*(32*W*H) := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul ha hbb) ((Nat.sub_le a b).trans ha)) hhigh
      _ = (32*W)^4 * (H^2)^2 := by ring
      _ ≤ (32*W)^4 * (U^2*m)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
      _ = _ := by ring

theorem rational_point {s : Seed} (hd : Direction (vector s))
    (he : quartic (vector s) = modulus s.1 ^ 2 * twist s) :
    (twist s : ℚ) * (modulus s.1 / ((vector s).2:ℚ)^2)^2 =
      ((vector s).1 / ((vector s).2:ℚ))^3 - (vector s).1 / ((vector s).2:ℚ) := by
  let a := (vector s).1
  let b := (vector s).2
  have hb : (b:ℚ) ≠ 0 := by exact_mod_cast hd.den.ne'
  have hle : b ≤ a := by have hh : 3*b < a := hd.cone; omega
  have hq : (a:ℚ) * b * (a-b:ℕ) * (a+b) = (modulus s.1:ℚ)^2 * twist s := by
    exact_mod_cast he
  rw [Nat.cast_sub hle] at hq
  change (twist s : ℚ) * (modulus s.1 / (b:ℚ)^2)^2 = (a / (b:ℚ))^3 - a / (b:ℚ)
  field_simp
  linarith

end BeyondBox.TwistLogTest
