module

public import BeyondBox.TwistFrames.Basic
public import Mathlib.Data.Rat.Lemmas

/-!
# The two signed representatives of an actual rational direction
-/

@[expose] public section

noncomputable section

open Real Finset Filter BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open scoped Classical

namespace BeyondBox.TwistCensus

def realPair (v : Vec) : ℝ × ℝ := (v.1, v.2)

def regular (v : Vec) := VPrim v ∧ v.2 ≠ 0

def arg (v : Vec) : ℚ := v.1 / (v.2 : ℚ)

def side (v : Vec) : Bool := decide (0 < v.2)

def signed (x : ℚ) (s : Bool) : Vec :=
  if s then (x.num, x.den) else (-x.num, -(x.den : ℤ))

lemma signed_arg (x : ℚ) (s : Bool) : arg (signed x s) = x := by
  cases s <;> simp [arg, signed, Rat.num_div_den]

lemma signed_side (x : ℚ) (s : Bool) : side (signed x s) = s := by
  cases s <;> simp [side, signed, x.den_pos]

lemma signed_regular (x : ℚ) (s : Bool) : regular (signed x s) := by
  cases s <;> simp [regular, VPrim, signed, x.den_ne_zero] <;> exact x.reduced

lemma signed_H (x : ℚ) (s : Bool) : H (signed x s) = naive x := by
  cases s <;> simp [signed, H, naive]

lemma signed_value (A B : ℤ) (x : ℚ) (s : Bool) :
    Q A B (signed x s) = rawQ A B x := by
  cases s <;> simp [signed, Q, G, rawQ]
  ring

variable {A B : ℤ} {v w : Vec}

lemma arg_inverse (hv : regular v) : signed (arg v) (side v) = v := by
  obtain ⟨hp, hn⟩ := hv
  rcases lt_or_gt_of_ne hn with h | h
  · have hc : (-v.1).natAbs.Coprime (-v.2).natAbs := by simpa [VPrim] using hp
    have he : arg v = ((-v.1 : ℤ) : ℚ) / ((-v.2 : ℤ) : ℚ) := by simp [arg]
    have hn := Rat.num_div_eq_of_coprime (neg_pos.mpr h) hc
    have hd := Rat.den_div_eq_of_coprime (neg_pos.mpr h) hc
    have hneg : side v = false := by simp [side, h.not_gt]
    rw [signed, hneg, he, hn, hd]
    simp
  · have hn := Rat.num_div_eq_of_coprime h hp
    have hd := Rat.den_div_eq_of_coprime h hp
    have hpos : side v = true := by simp [side, h]
    rw [signed, hpos, arg, hn, hd]
    simp

lemma H_eq (hv : regular v) : H v = naive (arg v) := by
  exact (congrArg H (arg_inverse hv)).symm.trans (signed_H _ _)

lemma H_pos (hv : regular v) : 0 < H v :=
  lt_of_lt_of_le (abs_pos.mpr (by exact_mod_cast hv.2 : (v.2 : ℝ) ≠ 0)) (le_max_right _ _)

lemma raw_eq (hv : regular v) : rawQ A B (arg v) = Q A B v := by
  rw [← signed_value _ _ _ (side v), arg_inverse hv]

lemma value_cast (A B : ℤ) (v : Vec) :
    (Q A B v : ℝ) = realQ A B (realPair v) := by
  simp [Q, G, realQ, realG, realPair]

lemma height_norm (v : Vec) : ‖realPair v‖ = H v := by
  simp [realPair, H, Prod.norm_def]

theorem cross_ne (hv : regular v) (hw : regular w) (hs : side v = side w)
    (hne : v ≠ w) : cross v w ≠ 0 := by
  intro h
  have he : arg v = arg w := by
    rw [arg, arg, div_eq_div_iff (by exact_mod_cast hv.2) (by exact_mod_cast hw.2)]
    unfold cross at h
    exact_mod_cast sub_eq_zero.mp h
  apply hne
  exact (arg_inverse hv).symm.trans (by rw [he, hs, arg_inverse hw])


end BeyondBox.TwistCensus
