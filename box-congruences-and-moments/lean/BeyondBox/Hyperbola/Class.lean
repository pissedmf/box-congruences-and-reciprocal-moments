module

public import BeyondBox.Hyperbola.Good

/-!
# Solving a fixed row by Bézout and computing its period
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Endpoint
open scoped Topology

namespace Hyperbola

variable {a h : ℤ} {q d j b u v m n : ℕ} {x X y Y U V Z C : ℝ}

variable {w : ℤ}

theorem required (hp : congr a h q (u,v)) : (q.gcd u:ℤ) ∣ h := by
  have hl : (q.gcd u:ℤ) ∣ q := by exact_mod_cast Nat.gcd_dvd_left q u
  have hr : (q.gcd u:ℤ) ∣ u := by exact_mod_cast Nat.gcd_dvd_right q u
  exact (dvd_sub_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr a) (v:ℤ))).mp
    (hl.trans hp)

theorem witness (ha : IsCoprime a (q:ℤ)) (hh : (q.gcd u:ℤ) ∣ h) :
    ∃ w : ℤ, (q:ℤ) ∣ a*u*w-h := by
  obtain ⟨r,s,he⟩ := ha
  obtain ⟨k,rfl⟩ := hh
  have hi := Int.gcd_eq_gcd_ab (q:ℤ) (u:ℤ)
  rw [Int.gcd_natCast_natCast] at hi
  generalize Int.gcdA (q:ℤ) (u:ℤ) = t at hi
  generalize Int.gcdB (q:ℤ) (u:ℤ) = z at hi
  refine ⟨r*z*k,-s*u*z*k-t*k,?_⟩
  linear_combination (u:ℤ)*z*k*he - k*hi

theorem period (hq : 0 < q) (ha : IsCoprime a (q:ℤ))
    (hw : (q:ℤ) ∣ a*u*w-h) :
    congr a h q (u,v) ↔ ((q/q.gcd u:ℕ):ℤ) ∣ w-v := by
  have hi : (q:ℤ) ∣ a*u*v-h ↔ (q:ℤ) ∣ a*((u:ℤ)*(w-v)) := by
    rw [show a*((u:ℤ)*(w-v)) = a*u*w-h-(a*u*v-h) by ring,dvd_sub_right hw]
  change ((q:ℤ) ∣ a*u*v-h) ↔ _
  rw [hi]
  constructor
  · intro hx
    have hv := ha.symm.dvd_of_dvd_mul_left hx
    rw [mul_sub,← Int.modEq_iff_dvd] at hv
    rw [Int.natCast_ediv,← Int.gcd_natCast_natCast,← Int.modEq_iff_dvd]
    exact Int.ModEq.cancel_left_div_gcd (by exact_mod_cast hq) hv
  intro hx
  have hd : (q.gcd u:ℤ) ∣ u := by exact_mod_cast Nat.gcd_dvd_right q u
  have ht := mul_dvd_mul hd hx
  rw [← Nat.cast_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_left q u)] at ht
  exact dvd_mul_of_dvd_right ht _

end Hyperbola

end BeyondBox.Pairs
