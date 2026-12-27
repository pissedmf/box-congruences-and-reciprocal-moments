module

public import BeyondBox.TwistFrames.Labels
public import Mathlib.Tactic.LinearCombination

/-!
# The exact square part and the two projective charts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections

variable {A B : ℤ} {v w : Vec} {r : Root} {u : ℕ}

theorem sq_spec (h : 0 < Q A B v) : isSquarePart (Q A B v) (sq A B v) := by
  obtain ⟨m,d,he,hd⟩ := exists_sq_mul_squarefree (Q A B v).natAbs
  have hq : Q A B v = (d:ℤ)*m^2 := by
    rw [Int.eq_natAbs_of_nonneg h.le, ← he, mul_comm]
    push_cast
    rfl
  have hm : 0 < m := Nat.pos_of_ne_zero (by
    intro hm
    rw [hm] at hq
    simp at hq
    exact h.ne' hq)
  have Hm : isSquarePart (Q A B v) m := ⟨hm,d,hd,hq⟩
  rwa [sq,squarePart_eq Hm]

theorem int_sq_dvd {u : ℕ} {a : ℤ} : (u:ℤ)^2 ∣ a ↔ u^2 ∣ a.natAbs := by
  rw [← Int.natCast_dvd, Nat.cast_pow]

theorem sq_dvd (h : 0 < Q A B v) : (sq A B v)^2 ∣ (Q A B v).natAbs := by
  obtain ⟨_,d,_,hd⟩ := sq_spec h
  exact int_sq_dvd.mp (by rw [hd]; exact dvd_mul_left _ _)

theorem coprime_G (A B : ℤ) (h : VPrim v) : v.2.natAbs.Coprime (G A B v).natAbs := by
  have hs : IsCoprime v.1 v.2 := Int.isCoprime_iff_nat_coprime.mpr h
  apply Int.isCoprime_iff_nat_coprime.mp
  rw [show G A B v = v.1^3 + v.2*(A*v.1*v.2+B*v.2^2) by unfold G; ring]
  exact (show IsCoprime v.2 (v.1^3) from hs.symm.pow_right).add_mul_left_right _

private theorem split_dvd {a b : ℕ} (hu : 0 < u) (hc : a.Coprime b)
    (h : u^2 ∣ a*b) :
    ∃ d : ℕ, d ∣ u ∧ d.Coprime (u/d) ∧ d^2 ∣ a ∧ (u/d)^2 ∣ b ∧ (u/d).Coprime a := by
  let d := u.gcd a
  have hd : 0 < d := Nat.gcd_pos_of_pos_left a hu
  have hud : d ∣ u := Nat.gcd_dvd_left _ _
  have had : d ∣ a := Nat.gcd_dvd_right _ _
  have hgb : u/d ∣ b := by
    refine (Nat.coprime_div_gcd_div_gcd hd).dvd_of_dvd_mul_left ?_
    apply Nat.dvd_of_mul_dvd_mul_left hd
    rw [Nat.mul_div_cancel' hud, ← mul_assoc, Nat.mul_div_cancel' had]
    exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) h
  have hga := Nat.Coprime.of_dvd_left hgb hc.symm
  exact ⟨d,hud,Nat.Coprime.of_dvd_left had hga.symm,
    ((Nat.Coprime.of_dvd_left had hc).pow_left 2).dvd_of_dvd_mul_right
      (dvd_trans (pow_dvd_pow_of_dvd hud 2) h),
    (hga.pow_left 2).dvd_of_dvd_mul_left
      (dvd_trans (pow_dvd_pow_of_dvd (Nat.div_dvd_of_dvd hud) 2) h),hga⟩

theorem cubic_difference (A B : ℤ) (v : Vec) (t : ℤ) :
    v.1 - t*v.2 ∣ G A B v - (t^3 + A*t + B)*v.2^3 := by
  refine ⟨v.1^2+v.1*t*v.2+(t*v.2)^2+A*v.2^2,?_⟩
  unfold G
  ring

private theorem affine_lift {g : ℕ} (hg : 0 < g) (hb : g.Coprime v.2.natAbs)
    (hd : g^2 ∣ (G A B v).natAbs) :
    ∃ t : ℕ, t < g^2 ∧ (g:ℤ)^2 ∣ (t:ℤ)^3 + A*t + B ∧ (g:ℤ)^2 ∣ v.1 - (t:ℤ)*v.2 := by
  have : NeZero (g^2) := ⟨by positivity⟩
  have hc : IsCoprime ((g:ℤ)^2) v.2 := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa using hb.pow_left 2
  have hp : IsCoprime ((g:ℤ)^2) (v.2^3) := hc.pow_right
  obtain ⟨x,y,he⟩ := hc
  let t := ((v.1*y:ℤ) : ZMod (g^2)).val
  have ht : (g:ℤ)^2 ∣ v.1 - (t:ℤ)*v.2 := by
    have he' : (g:ℤ)^2 ∣ v.1*y-(t:ℤ) := by
      rw [← Nat.cast_pow, ← Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff]
      simp only [t, Int.cast_natCast, ZMod.natCast_zmod_val]
    obtain ⟨c,hc⟩ := he'
    refine ⟨v.1*x+c*v.2,?_⟩
    linear_combination -v.1 * he + v.2 * hc
  refine ⟨t,ZMod.val_lt _, hp.dvd_of_dvd_mul_right ?_,ht⟩
  have hu := dvd_trans ht (cubic_difference A B v (t:ℤ))
  simpa using dvd_sub (int_sq_dvd.mpr hd) hu

theorem tag_spec (h : VPrim v) (hu : 0 < u) (hd : u^2 ∣ (Q A B v).natAbs) :
    IsRoot A B u (tag A B u v) ∧ Span u (tag A B u v) v := by
  rw [Q,Int.natAbs_mul] at hd
  obtain ⟨d,hd,hc,hb,hg,hg'⟩ := split_dvd hu (coprime_G A B h) hd
  have hpos := Nat.div_pos (Nat.le_of_dvd hu hd) (Nat.pos_of_dvd_of_pos hd hu)
  obtain ⟨t,ht,hg,htb⟩ := affine_lift hpos hg' hg
  have he : ∃ r, IsRoot A B u r ∧ Span u r v :=
    ⟨(d,t),⟨hu,hd,hc,ht,hg⟩,int_sq_dvd.mpr hb,htb⟩
  simp only [tag,he,↓reduceDIte]
  exact he.choose_spec

theorem span_cross (hr : IsRoot A B u r) (hv : Span u r v) (hw : Span u r w) :
    (u:ℤ)^2 ∣ cross v w := by
  let g := u/r.1
  have he : (u:ℤ)^2 = (r.1:ℤ)^2 * (g:ℤ)^2 := by
    rw [← mul_pow, ← Nat.cast_mul, Nat.mul_div_cancel' hr.2.1]
  have hc : IsCoprime ((r.1:ℤ)^2) ((g:ℤ)^2) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa only [Int.natAbs_pow,Int.natAbs_natCast] using hr.2.2.1.pow 2 2
  rw [he]
  apply hc.mul_dvd
  · exact dvd_sub (dvd_mul_of_dvd_right hw.1 _) (dvd_mul_of_dvd_right hv.1 _)
  · rw [show cross v w = (v.1-r.2*v.2)*w.2-(w.1-r.2*w.2)*v.2 by unfold cross; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hv.2 _) (dvd_mul_of_dvd_left hw.2 _)

end BeyondBox.TwistFrames
