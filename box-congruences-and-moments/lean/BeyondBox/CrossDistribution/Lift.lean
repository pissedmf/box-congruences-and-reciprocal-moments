module

public import BeyondBox.CrossDistribution.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Int.Basic

/-!
# The simultaneous residue class and small rational resonances
-/

@[expose] public section

noncomputable section

open BeyondBox.CrossBase
open scoped Classical

namespace BeyondBox.CrossDistribution

/-- The quadratic part and the constant part of an integral residue representative. -/
structure Lift (P j θ r v n : ℕ) where
  B : ℤ
  A : ℤ
  quad : (n:ℤ)^2 ∣ (r:ℤ)*B - (θ:ℤ)*j*(v:ℤ)^2*P
  const : (P:ℤ) ∣ (r:ℤ)*(n:ℤ)^2*A - 1

variable {P j θ r v n : ℕ}

theorem make_lift (j θ v : ℕ) (hr : r.Coprime P) (hn : (r*P).Coprime n) :
    Nonempty (Lift P j θ r v n) := by
  obtain ⟨h₁,h₂⟩ := Nat.coprime_mul_iff_left.mp hn
  have hx : IsCoprime (r:ℤ) ((n:ℤ)^2) :=
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using h₁) :
      IsCoprime (r:ℤ) (n:ℤ)).pow_right
  have hy : IsCoprime ((r:ℤ)*(n:ℤ)^2) (P:ℤ) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using
      hr.mul_left (h₂.symm.pow_left 2)
  obtain ⟨x,y,hx⟩ := hx
  obtain ⟨c,d,hy⟩ := hy
  let T : ℤ := (θ:ℤ)*j*(v:ℤ)^2*P
  refine ⟨⟨x*T,c,⟨-y*T,?_⟩,⟨-d,?_⟩⟩⟩
  · change (r:ℤ)*(x*T)-T = _
    linear_combination T*hx
  linear_combination hy

namespace Lift

def modulus (P r n : ℕ) : ℤ := (r:ℤ)*P*(n:ℤ)^2

def residue (l : Lift P j θ r v n) (z : ℕ) : ℤ :=
  (r:ℤ)*P*l.B*(z:ℤ)^2 + (r:ℤ)*(n:ℤ)^2*l.A

def leading (l : Lift P j θ r v n) : ℝ := (l.B:ℝ)/(n:ℝ)^2

def offset (l : Lift P j θ r v n) : ℝ := (l.A:ℝ)/P

variable (l : Lift P j θ r v n)

private theorem mod_r (z) : (r:ℤ) ∣ l.residue z :=
  dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

private theorem mod_P (z) : (P:ℤ) ∣ l.residue z - 1 := by
  rw [residue, add_sub_assoc]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    l.const

private theorem mod_n (z : ℕ) :
    (n:ℤ)^2 ∣ l.residue z - (θ:ℤ)*j*((v:ℤ)*P*z)^2 := by
  obtain ⟨x,hx⟩ := l.quad
  refine ⟨x*P*(z:ℤ)^2 + (r:ℤ)*l.A,?_⟩
  unfold residue
  linear_combination (P:ℤ)*(z:ℤ)^2*hx

theorem iff_residue (hr : r.Coprime P) (hn : (r*P).Coprime n) (a z : ℕ) :
    modulus P r n ∣ (a:ℤ) - l.residue z ↔
      r ∣ a ∧ (P:ℤ) ∣ (a:ℤ) - 1 ∧ (n:ℤ)^2 ∣ (a:ℤ) - (θ:ℤ)*j*((v:ℤ)*P*z)^2 := by
  rw [← Int.natCast_dvd_natCast]
  constructor
  · intro h
    have h₁ := dvd_trans (show (r:ℤ) ∣ modulus P r n from
      dvd_mul_of_dvd_left (dvd_mul_right _ _) _) h
    have h₂ := dvd_trans (show (P:ℤ) ∣ modulus P r n from
      dvd_mul_of_dvd_left (dvd_mul_left _ _) _) h
    have h₃ := dvd_trans (show (n:ℤ)^2 ∣ modulus P r n from dvd_mul_left _ _) h
    exact ⟨by simpa only [sub_add_cancel] using dvd_add h₁ (l.mod_r z),
      by simpa only [sub_add_sub_cancel] using dvd_add h₂ (l.mod_P z),
      by simpa only [sub_add_sub_cancel] using dvd_add h₃ (l.mod_n z)⟩
  rintro ⟨h₁,h₂,h₃⟩
  have ha : IsCoprime (r:ℤ) (P:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hr)
  have hb : IsCoprime ((r:ℤ)*P) (n:ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_mul] using hn)
  apply hb.pow_right.mul_dvd
  · apply ha.mul_dvd
    · exact dvd_sub h₁ (l.mod_r _)
    simpa only [sub_sub_sub_cancel_right] using dvd_sub h₂ (l.mod_P z)
  simpa only [sub_sub_sub_cancel_right] using dvd_sub h₃ (l.mod_n z)

theorem resonant {s : Scale} (hn : 0 < n) (h : ℕ) (hh : 0 < h) (ht : (h:ℝ) ≤ s.t^58)
    (a : ℤ) (ha : |(h:ℝ) * l.leading - a| ≤ s.t^40 / (s.W/((v:ℝ)*P))^2) :
    Resonant s P j θ r v n := by
  let z : ℤ := (h:ℤ)*l.B - a*(n:ℤ)^2
  refine ⟨h,z,hh,ht,?_,?_⟩
  · obtain ⟨x,hx⟩ := l.quad
    refine ⟨(h:ℤ)*x - (r:ℤ)*a,?_⟩
    unfold z
    linear_combination (h:ℤ)*hx
  have he : (z:ℝ) = ((h:ℝ) * l.leading - a) * (n:ℝ)^2 := by
    unfold z leading
    push_cast
    field_simp
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg (n:ℝ))]
  refine (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by nlinarith [show 0 ≤ s.t^40 * (n:ℝ)^2 by positivity])
    (sq_nonneg _)

end Lift

end BeyondBox.CrossDistribution
