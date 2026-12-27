module

public import BeyondBox.CrossLarge.Labels
public import BeyondBox.CrossLarge.Weights

/-!
# Removing a common prime without summing over all possible primes
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.CrossBase
open scoped Classical

namespace BeyondBox.CrossLarge


variable {s : Scale} {y : Entry} {p n : ℕ}

def multiplier (L : ℝ) (e : Bool) (i p : ℕ) : ℕ :=
  if e then p * (i+1) else ⌈L^2⌉₊ + i

def Stratum (L : ℝ) (e : Bool) (i : ℕ) (y : Entry) : Prop :=
  weight L e i ≤ content y ∧ ∃ p, p ∣ (reduced y).2 ∧ content y = multiplier L e i p

theorem joint_dvd (h : Joint y.2 p) : p ∣ content y ∧ p^2 ∣ (addr y).2 := by
  have hb : p^2 ∣ (addr y).2 :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h.2 _) _
  exact ⟨Nat.dvd_gcd h.1 (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hb), hb⟩

theorem common_stratum (hg : 0 < content y) (hn : content y ≤ n) (h : BigCommon s y) :
    ∃ e : Bool, ∃ i ∈ range n, Stratum (s.t^270) e i y := by
  obtain ⟨p,hp,hL,hj⟩ := h
  obtain ⟨hd,hb⟩ := joint_dvd (y := y) hj
  have h1 : 1 ≤ s.t^270 := one_le_pow₀ s.start
  by_cases hsq : p^2 ∣ content y
  · have hle : ⌈(s.t^270)^2⌉₊ ≤ content y := by
      refine Nat.ceil_le.mpr ((pow_le_pow_left₀ (zero_le_one.trans h1) hL.le 2).trans ?_)
      exact_mod_cast Nat.le_of_dvd hg hsq
    have hpos : 1 ≤ ⌈(s.t^270)^2⌉₊ := by
      exact_mod_cast (one_le_pow₀ h1 (n := 2)).trans (Nat.le_ceil ((s.t^270)^2))
    let i := content y - ⌈(s.t^270)^2⌉₊
    have hi : content y = ⌈(s.t^270)^2⌉₊ + i := (Nat.add_sub_of_le hle).symm
    refine ⟨false, i, mem_range.mpr (by omega), ?_, 1, one_dvd _, hi⟩
    change (s.t^270)^2 + (i:ℝ) ≤ (content y:ℝ)
    rw [hi, Nat.cast_add]
    exact add_le_add_left (Nat.le_ceil _) _
  obtain ⟨m, hem⟩ := hd
  have hm : 0 < m := Nat.pos_of_ne_zero (fun he => hg.ne' (by rw [hem,he,mul_zero]))
  have mp : ¬ p ∣ m := by
    intro hx
    apply hsq
    rw [sq,hem]
    exact mul_dvd_mul_left p hx
  have hpw : p ∣ (reduced y).2 := by
    apply (hp.coprime_iff_not_dvd.mpr mp).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hp.pos
    rw [← mul_assoc, ← hem, (recover y).2, ← sq]
    exact hb
  have hmle : m ≤ content y := Nat.le_of_dvd hg (by rw [hem]; exact dvd_mul_left _ _)
  refine ⟨true, m-1, mem_range.mpr (by omega), ?_, p, hpw, ?_⟩
  · change s.t ^ 270 * (1 + ((m-1:ℕ):ℝ)) ≤ (content y:ℝ)
    rw [hem, Nat.cast_mul, add_comm, ← Nat.cast_succ, show (m-1).succ = m by omega]
    exact mul_le_mul_of_nonneg_right hL.le (Nat.cast_nonneg _)
  · change content y = p * (m-1+1)
    rw [Nat.sub_add_cancel hm, hem]

end BeyondBox.CrossLarge
