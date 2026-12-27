module

public import BeyondBox.CrossSmall.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.RingTheory.Int.Basic

/-!
# The primitive vector retains a large square divisor
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossSmall

open BeyondBox.TwistAsymptotic BeyondBox.CrossBase

variable {A B : ℤ} {s : Scale} {P : ℕ} {z : Triple}

private theorem primitive {a : ℤ} {b : ℕ} (hb : 0 < b) :
    ∃ (g : ℕ) (v : ℤ × ℤ), 0 < g ∧ a = (g:ℤ)*v.1 ∧ (b:ℤ) = (g:ℤ)*v.2 ∧
      IsCoprime v.1 v.2 ∧ 0 < v.2 := by
  let g := Nat.gcd a.natAbs b
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hb
  obtain ⟨u,hu⟩ : (g:ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  obtain ⟨v,hv⟩ : g ∣ b := Nat.gcd_dvd_right _ _
  have h1 : a.natAbs / g = u.natAbs := by
    have hu' : a.natAbs = g * u.natAbs := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hu
    rw [hu',Nat.mul_div_cancel_left _ hg]
  have h2 : b/g = v := by rw [hv,Nat.mul_div_cancel_left _ hg]
  have hc : (a.natAbs/g).Coprime (b/g) := Nat.coprime_div_gcd_div_gcd hg
  rw [h1,h2] at hc
  have hv' : 0 < v := Nat.pos_of_ne_zero (fun h => by simp [h,hb.ne'] at hv)
  refine ⟨g,(u,v),hg,hu,?_,Int.isCoprime_iff_nat_coprime.mpr ?_,?_⟩
  · change (b:ℤ) = (g:ℤ)*(v:ℤ)
    exact_mod_cast hv
  · change u.natAbs.Coprime (v:ℤ).natAbs
    simpa only [Int.natAbs_natCast] using hc
  · change 0 < (v:ℤ)
    exact_mod_cast hv'

theorem primitive_factor {q b : ℕ} {a : ℤ} (hb : 0 < b) (hq : 0 < q)
    (hf : Squarefree q) (hd : (q:ℤ)^2 ∣ binary A B a b) (hn : binary A B a b ≠ 0) :
    ∃ (g : ℕ) (v : ℤ × ℤ) (m : ℕ),
      0 < g ∧ a = (g:ℤ)*v.1 ∧ (b:ℤ) = (g:ℤ)*v.2 ∧ IsCoprime v.1 v.2 ∧
      0 < v.2 ∧ binary A B v.1 v.2 ≠ 0 ∧ 0 < m ∧
      (m:ℤ)^2 ∣ v.2 * binary A B v.1 v.2 ∧ q ≤ g*m := by
  obtain ⟨g,v,hg,hu,hv,hc,hv'⟩ := primitive (a := a) hb
  let m := q / Nat.gcd q g
  have hmul : Nat.gcd q g * m = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm => by rw [hm,mul_zero] at hmul; omega
  have hdiv : m ∣ q := ⟨Nat.gcd q g, hmul.symm.trans (mul_comm _ _)⟩
  have hc' : m.Coprime g := Nat.coprime_div_gcd_of_squarefree hf
  have hc'' : IsCoprime ((m:ℤ)^2) ((g:ℤ)^3) := by
    apply IsCoprime.pow
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa only [Int.natAbs_natCast] using hc'
  have he : binary A B a b = (g:ℤ)^3 * binary A B v.1 v.2 := by
    rw [hu,hv]
    unfold binary
    ring
  rw [he] at hd hn
  refine ⟨g,v,m,hg,hu,hv,hc,hv',right_ne_zero_of_mul hn,hm,?_,?_⟩
  · apply dvd_mul_of_dvd_right
    apply hc''.dvd_of_dvd_mul_left
    exact (pow_dvd_pow_of_dvd (show (m:ℤ) ∣ q by exact_mod_cast hdiv) _).trans hd
  · exact hmul.ge.trans (Nat.mul_le_mul_right _ (Nat.gcd_le_right q hg))

end BeyondBox.CrossSmall
