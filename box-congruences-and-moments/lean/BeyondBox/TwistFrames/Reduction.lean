module

public import BeyondBox.TwistFrames.Roots

/-!
# Reduction of the root and uniqueness of the primitive chart
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections

variable {A B : ℤ} {v : Vec} {r s : Root} {u m : ℕ}

theorem split_index (hr : IsRoot A B u r) : r.1 * (u/r.1) = u :=
  Nat.mul_div_cancel' hr.2.1

theorem index_pos (hr : IsRoot A B u r) : 0 < u / r.1 :=
  Nat.div_pos (Nat.le_of_dvd hr.1 hr.2.1) (Nat.pos_of_dvd_of_pos hr.2.1 hr.1)

theorem span_square (hr : IsRoot A B u r) (hv : Span u r v) :
    u^2 ∣ (Q A B v).natAbs := by
  have hG := dvd_trans hv.2 (cubic_difference A B v (r.2:ℤ))
  have hg : (((u/r.1:ℕ):ℤ)^2 ∣ G A B v) := by
    have ht := dvd_add hG (dvd_mul_of_dvd_left hr.2.2.2.2 (v.2^3))
    convert ht using 1
    ring
  rw [Q,Int.natAbs_mul]
  have hd := mul_dvd_mul (int_sq_dvd.mp hv.1) (int_sq_dvd.mp hg)
  rwa [← mul_pow, split_index hr] at hd

theorem span_coprime (h : VPrim v) (hv : Span u r v) :
    (u/r.1).Coprime v.2.natAbs := by
  have hc : IsCoprime v.1 v.2 := Int.isCoprime_iff_nat_coprime.mpr h
  have ht : IsCoprime (v.1 - (r.2:ℤ)*v.2) v.2 := by
    rw [sub_eq_add_neg, ← neg_mul]
    exact hc.add_mul_right_left _
  have hh : IsCoprime ((u/r.1 : ℕ):ℤ) v.2 :=
    ht.of_isCoprime_of_dvd_left (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hv.2)
  simpa only [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp hh

theorem span_first (h : VPrim v) (hr : IsRoot A B u r) (hv : Span u r v) :
    u.gcd v.2.natAbs = r.1 := by
  have hd : r.1 ∣ v.2.natAbs :=
    dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (int_sq_dvd.mp hv.1)
  have he := Nat.gcd_mul_of_coprime_of_dvd (span_coprime h hv) hd
  rwa [mul_comm,split_index hr] at he

theorem span_unique (h : VPrim v) (hr : IsRoot A B u r) (hs : IsRoot A B u s)
    (hv : Span u r v) (hw : Span u s v) : r = s := by
  have he := (span_first h hr hv).symm.trans (span_first h hs hw)
  apply Prod.ext he
  have hc : IsCoprime (((u / r.1 : ℕ):ℤ)^2) v.2 := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa only [Int.natAbs_natCast,Int.natAbs_pow] using (span_coprime h hv).pow_left 2
  have hs' := hs.2.2.2.1
  have hw' := hw.2
  rw [← he] at hs' hw'
  refine Nat.ModEq.eq_of_lt_of_lt ?_ hr.2.2.2.1 hs'
  rw [Nat.modEq_iff_dvd, Nat.cast_pow]
  apply hc.dvd_of_dvd_mul_right
  rw [show ((s.2:ℤ)-r.2)*v.2 = (v.1 - (r.2:ℤ)*v.2)-(v.1 - (s.2:ℤ)*v.2) by ring]
  exact dvd_sub hv.2 hw'

theorem tag_eq (h : VPrim v) (hr : IsRoot A B u r) (hv : Span u r v) :
    tag A B u v = r := by
  obtain ⟨h₁,h₂⟩ := tag_spec h hr.1 (span_square hr hv)
  exact span_unique h h₁ hr h₂ hv

def down (m : ℕ) (r : Root) : Root :=
  (m.gcd r.1, r.2 % (m / m.gcd r.1)^2)

theorem down_factors (hm : m ∣ u) (hr : IsRoot A B u r) :
    m.gcd r.1 * m.gcd (u/r.1) = m := by
  rw [← hr.2.2.1.gcd_mul,split_index hr,Nat.gcd_eq_left hm]

theorem down_index (hm : m ∣ u) (hr : IsRoot A B u r) :
    m / m.gcd r.1 = m.gcd (u/r.1) := by
  have hp : 0 < m := Nat.pos_of_dvd_of_pos hm hr.1
  exact Nat.div_eq_of_eq_mul_right (Nat.gcd_pos_of_pos_left _ hp) (down_factors hm hr).symm

theorem cubic_lift {m x y : ℕ} (hc : x ≡ y [MOD m^2])
    (h : (m:ℤ)^2 ∣ (x:ℤ)^3 + A*x + B) :
    (m:ℤ)^2 ∣ (y:ℤ)^3 + A*y + B := by
  have hf := hc.dvd
  rw [Nat.cast_pow] at hf
  have hg : (y:ℤ)^3+A*y+B = ((x:ℤ)^3+A*x+B) +
      ((y:ℤ)-x)*((y:ℤ)^2+x*y+(x:ℤ)^2+A) := by ring
  rw [hg]
  exact dvd_add h (dvd_mul_of_dvd_left hf _)

theorem down_root (hm : m ∣ u) (hr : IsRoot A B u r) : IsRoot A B m (down m r) := by
  have hp := Nat.pos_of_dvd_of_pos hm hr.1
  refine ⟨hp,Nat.gcd_dvd_left _ _,?_,?_,?_⟩
  · change (m.gcd r.1).Coprime (m / m.gcd r.1)
    rw [down_index hm hr]
    exact Nat.Coprime.of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _) hr.2.2.1
  · exact Nat.mod_lt _ (pow_pos (Nat.div_pos
      (Nat.le_of_dvd hp (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hp)) _)
  · refine cubic_lift (Nat.mod_modEq _ _).symm ?_
    apply int_sq_dvd.mpr
    rw [show (down m r).1 = m.gcd r.1 from rfl,down_index hm hr]
    exact dvd_trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right _ _) 2)
      (int_sq_dvd.mp hr.2.2.2.2)

theorem span_down (hm : m ∣ u) (hr : IsRoot A B u r) (hv : Span u r v) :
    Span m (down m r) v := by
  refine ⟨int_sq_dvd.mpr (dvd_trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right _ _) 2)
    (int_sq_dvd.mp hv.1)), ?_⟩
  let d := m / m.gcd r.1
  have hd : d ∣ u/r.1 := by unfold d; rw [down_index hm hr]; exact Nat.gcd_dvd_right _ _
  have ha := int_sq_dvd.mpr (dvd_trans (pow_dvd_pow_of_dvd hd 2) (int_sq_dvd.mp hv.2))
  have hb := (Nat.mod_modEq r.2 (d^2)).dvd
  rw [Nat.cast_pow] at hb
  have hc := dvd_add ha (dvd_mul_of_dvd_left hb v.2)
  rw [show v.1-(r.2:ℤ)*v.2+((r.2:ℤ)-(r.2%(d^2):ℕ))*v.2 =
    v.1-((r.2%(d^2):ℕ):ℤ)*v.2 by ring] at hc
  exact hc

end BeyondBox.TwistFrames
