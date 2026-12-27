module

public import BeyondBox.CommonFrequency.Domain

/-!
# Rows of a translated product count and their gcd strata
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q Q g z i n R a : ℕ}

theorem row_nonneg (I : Finset ℕ) (R a : ℕ) (v : ZMod q) : 0 ≤ row I R a v := by
  unfold row
  positivity

/-- `offset g z t` counts multiples of `g` in `(z,z+t]`. -/
def offset (g z t : ℕ) : ℕ := (z+t)/g - z/g

theorem offset_add (g z t : ℕ) :
    z/g + offset g z t = (z+t)/g :=
  Nat.add_sub_of_le (Nat.div_le_div_right (Nat.le_add_right _ _))

theorem offset_mono (g z : ℕ) {t u : ℕ} (h : t ≤ u) : offset g z t ≤ offset g z u :=
  Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.add_le_add_left h _)) _

theorem offset_bounds (hg : 0 < g) (z t : ℕ) :
    g * offset g z t ≤ t + g ∧ t/g ≤ offset g z t := by
  have hm := Nat.mod_lt z hg
  have hz := Nat.mod_add_div z g
  have hs := Nat.div_mul_le_self (z+t) g
  rw [← offset_add,add_mul,mul_comm _ g,mul_comm (offset _ _ _) g] at hs
  have hb : z/g + t/g ≤ (z+t)/g := by
    rw [Nat.le_div_iff_mul_le hg,add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  rw [← offset_add] at hb
  omega

def sites (Q z l u M : ℕ) : Finset (ℕ × ℕ) :=
  (segmentN M) ×ˢ ((Ioc l u).filter fun x => (z+x).Coprime Q)

def point (Q z : ℕ) (p : ℕ × ℕ) : ZMod Q := p.1 * ((↑(z + p.2) : ZMod Q)⁻¹)

def stratum (q g z i n R : ℕ) : Finset (ℕ × ℕ) :=
  sites (q/g) (z/g) (offset g z i) (offset g z (i+n)) (R/g)

def liftPair (g z : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (g*p.1,g*(z/g+p.2))

def fiber (q g : ℕ) (s : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  s.filter fun p => p.2.gcd q = g

theorem scaled_congruence [NeZero q] (hg : 0 < g) (he : q = g*Q) (hc : a.Coprime q)
    {u : ℕ} (hu : u.Coprime Q) (j : ℕ) (v : ZMod q) :
    (a : ZMod q) * ↑(g*u) * v = ↑(g*j) ↔
      (v.val : ZMod Q) = (a : ZMod Q)⁻¹ * ((j : ZMod Q) * (u : ZMod Q)⁻¹) := by
  have ha := hc.coprime_dvd_right (show Q ∣ q by rw [he]; exact dvd_mul_left _ _)
  have h1 : (a : ZMod q) * ↑(g*u) * v = ↑(g*j) ↔
      (a : ZMod Q) * u * (v.val : ZMod Q) = j := by
    have hv : (v.val : ZMod q) = v := ZMod.natCast_zmod_val _
    conv => lhs; lhs; rhs; rw [← hv]
    rw [← Nat.cast_mul,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff,
      show a*(g*u)*v.val = g*(a*u*v.val) by ring,
      ← Nat.cast_mul,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
    subst q
    exact Nat.ModEq.mul_left_cancel_iff' hg.ne'
  rw [h1]
  have ha' := ZMod.coe_mul_inv_eq_one _ ha
  have hu' := ZMod.coe_mul_inv_eq_one _ hu
  constructor
  · intro h
    rw [← h]
    calc
      _ = ((a : ZMod Q) * (a : ZMod Q)⁻¹) * ((u : ZMod Q) * (u : ZMod Q)⁻¹) * v.val := by
        rw [ha',hu',one_mul,one_mul]
      _ = _ := by ring
  · intro h
    rw [h]
    calc
      _ = ((a : ZMod Q) * (a : ZMod Q)⁻¹) * ((u : ZMod Q) * (u : ZMod Q)⁻¹) * j := by ring
      _ = _ := by rw [ha',hu',one_mul,one_mul]

end BeyondBox.CommonFrequency
