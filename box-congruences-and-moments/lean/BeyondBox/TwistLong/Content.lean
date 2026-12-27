module

public import BeyondBox.TwistLong.Base
public import BeyondBox.TwistFrames.Roots

/-!
# Primitive direction of a shortest vector and an exact modulus divisor
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLong

open BeyondBox.TwistFrames BeyondBox.TwistAsymptotic

def scale (e : ℕ) (v : Vec) : Vec := ((e : ℤ) * v.1, (e : ℤ) * v.2)

theorem split_vector {v : Vec} (hn : v ≠ 0) :
    ∃ (e : ℕ) (w : Vec), 0 < e ∧ VPrim w ∧ scale e w = v := by
  let e := Nat.gcd v.1.natAbs v.2.natAbs
  obtain ⟨a, ha⟩ := (show (e : ℤ) ∣ v.1 from Int.gcd_dvd_left v.1 v.2)
  obtain ⟨b, hb⟩ := (show (e : ℤ) ∣ v.2 from Int.gcd_dvd_right v.1 v.2)
  have he : 0 < e := by
    by_contra! h
    have hz : e = 0 := by omega
    rw [hz, Nat.cast_zero, zero_mul] at ha hb
    exact hn (Prod.ext ha hb)
  have he' : e = e * Nat.gcd a.natAbs b.natAbs := by
    calc
      e = Nat.gcd v.1.natAbs v.2.natAbs := rfl
      _ = _ := by rw [ha, hb, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
  have hcop : a.natAbs.Coprime b.natAbs :=
    Nat.eq_of_mul_eq_mul_left he (he'.symm.trans (Nat.mul_one _).symm)
  exact ⟨e, (a, b), he, hcop, Prod.ext ha.symm hb.symm⟩

theorem height_scale (e : ℕ) (v : Vec) : H (scale e v) = (e : ℝ) * H v := by
  simp only [H, scale, Int.cast_mul, Int.cast_natCast, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) e)]
  exact (mul_max_of_nonneg _ _ (Nat.cast_nonneg e)).symm

theorem q_scale (A B : ℤ) (e : ℕ) (v : Vec) :
    Q A B (scale e v) = (e : ℤ) ^ 4 * Q A B v := by
  unfold Q G scale
  dsimp
  ring

variable {A B : ℤ} {u e : ℕ} {r : Root} {v : Vec}

/-- Linear divisibility before applying the quartic. The ordinary
homogeneous estimate would put a fourth power of e here. -/
theorem modulus_divides (hr : IsRoot A B u r) (hv : Span u r (scale e v)) :
    (u : ℤ) ^ 2 ∣ (e : ℤ) * Q A B v := by
  let g := u / r.1
  let t : ℤ := r.2
  have he : (u : ℤ) ^ 2 = (r.1 : ℤ) ^ 2 * (g : ℤ) ^ 2 := by
    rw [← mul_pow, ← Nat.cast_mul, Nat.mul_div_cancel' hr.2.1]
  have hc : IsCoprime ((r.1 : ℤ) ^ 2) ((g : ℤ) ^ 2) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using hr.2.2.1.pow 2 2
  rw [he]
  apply hc.mul_dvd
  · rw [Q, ← mul_assoc]
    exact dvd_mul_of_dvd_left hv.1 _
  have hm : (g : ℤ) ^ 2 ∣ (e : ℤ) * (v.1 - t * v.2) := by
    rw [mul_sub, mul_left_comm (e : ℤ) t]
    exact hv.2
  have hf : (g : ℤ) ^ 2 ∣ t ^ 3 + A * t + B := hr.2.2.2.2
  rw [Q, mul_left_comm]
  apply dvd_mul_of_dvd_right
  have hid : (e : ℤ) * G A B v = (e * (v.1 - t * v.2)) *
      (v.1 ^ 2 + t * v.1 * v.2 + (t ^ 2 + A) * v.2 ^ 2) +
      (t ^ 3 + A * t + B) * (e * v.2 ^ 3) := by unfold G; ring
  rw [hid]
  exact dvd_add (dvd_mul_of_dvd_left hm _) (dvd_mul_of_dvd_left hf _)

theorem index_dvd (hr : IsRoot A B u r) (hv : Span u r (scale e v)) :
    u ∣ e * (Q A B v).natAbs := by
  have hh := int_sq_dvd.mp (modulus_divides hr hv)
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hh
  exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hh

theorem square_bound (he : 0 < e) (hp : VPrim v) (hq : Q A B v ≠ 0)
    (hr : IsRoot A B u r) (hv : Span u r (scale e v)) :
    (u : ℝ) ≤ (e : ℝ) * weight A B v := by
  obtain ⟨hm, d, hsf, hd⟩ := part_split hq
  have h := int_sq_dvd.mp (modulus_divides hr hv)
  rw [Int.natAbs_mul, Int.natAbs_natCast, hd] at h
  have hdiv : u ^ 2 ∣ d * (e * squarePart |Q A B v|) ^ 2 := by
    convert dvd_mul_of_dvd_left h e using 1
    ring
  rw [TwistDirections.square_divisibility hsf (Nat.mul_pos he hm) hr.1] at hdiv
  rw [weight, ite_eq_left ⟨hp, hq⟩]
  exact_mod_cast Nat.le_of_dvd (Nat.mul_pos he hm) hdiv

end BeyondBox.TwistLong
