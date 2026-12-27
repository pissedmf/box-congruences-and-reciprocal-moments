module

public import BeyondBox.CubicFourier.Inputs

/-!
# Floor and period estimates for all four windows on the integral lattice
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

variable {H M l : ℝ} {p q r m b c : ℕ}

def shortLength (H : ℝ) := ⌊H ^ (1 / 16 : ℝ)⌋₊

def longLength (H : ℝ) (m p : ℕ) := ⌊H / m / (p : ℝ) ^ 2⌋₊

structure Regime (H M l : ℝ) (m : ℕ) : Prop where
  one : 1 ≤ H
  large : 4 ≤ H ^ (1 / 16 : ℝ)
  const : 0 ≤ M
  pos : 0 < m
  small : (m : ℝ) ≤ H ^ l
  lower : 0 < l
  upper : l < 1 / 100

namespace Regime

theorem width (h : Regime H M l m) : 4 * H ^ (7 / 8 : ℝ) ≤ H / m := by
  have h0 : 0 < H := by linarith [h.one]
  have hm : (0 : ℝ) < m := by exact_mod_cast h.pos
  rw [le_div_iff₀ hm]
  calc
    _ ≤ H ^ (1 / 16 : ℝ) * H ^ (7 / 8 : ℝ) * H ^ l := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right h.large (by positivity)) h.small
        (by positivity) (by positivity)
    _ = H ^ ((1 / 16 + 7 / 8 : ℝ) + l) := by rw [← Real.rpow_add h0, ← Real.rpow_add h0]
    _ ≤ H ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.one (by linarith [h.upper])
    _ = H := Real.rpow_one _

theorem short (h : Regime H M l m) (hb : (b : ℝ) ≤ 2 * H ^ (3 / 4 : ℝ)) :
    (b : ℝ) * shortLength H ≤ H / m := by
  have h0 : 0 < H := by linarith [h.one]
  have ht : (shortLength H : ℝ) ≤ H ^ (1 / 16 : ℝ) := Nat.floor_le (by positivity)
  calc
    _ ≤ (2 * H ^ (3 / 4 : ℝ)) * H ^ (1 / 16 : ℝ) := by gcongr
    _ = 2 * H ^ ((3 / 4 + 1 / 16 : ℝ)) := by rw [mul_assoc, ← Real.rpow_add h0]
    _ ≤ 4 * H ^ (7 / 8 : ℝ) :=
      mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le h.one (by norm_num))
        (by positivity) (by norm_num)
    _ ≤ _ := h.width

theorem ordinary [Fact p.Prime] (h : Regime H M l m) (hp : Grid.InBand H p)
    (hm : p.Coprime m) (hb : p.Coprime b) (hc : p.Coprime c)
    (h₁ : 0 < b) (h₂ : 0 < c) (h₃ : (b : ℝ) ≤ 2 * H ^ (3 / 4 : ℝ))
    (h₄ : (c : ℝ) ≤ 2 * H ^ (3 / 4 : ℝ)) :
    Fits (H/m) M (zeroDelta H) m p b c (shortLength H) (shortLength H) := by
  have h0 : 0 < H := by linarith [h.one]
  have ne {n : ℕ} (hn : p.Coprime n) : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp hn
  have ht : shortLength H ≤ p := by
    have hw : (shortLength H : ℝ) ≤ H ^ (1 / 16 : ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast hw.trans ((Real.rpow_le_rpow_of_exponent_le h.one
      (show (1 / 16 : ℝ) ≤ 3 / 8 by norm_num)).trans hp.2.1)
  exact ⟨by positivity,h.const,by unfold zeroDelta; positivity,h₁,h₂,mul_ne_zero (ne hm) (ne hb),
    mul_ne_zero (ne hm) (ne hc),ht,ht,h.short h₃,h.short h₄,(ordinary_sizes h.one).1,(ordinary_sizes h.one).2⟩

theorem long (h : Regime H M l m) (hp : Grid.InBand H p)
    (hp' : (p : ℝ) ≤ 2 * H ^ (7 / 16 : ℝ)) (hr : Grid.InBand H r) :
    1 ≤ H / m / (p : ℝ) ^ 2 ∧ longLength H m p ≤ r ∧
    ((p ^ 2 : ℕ) : ℝ) * longLength H m p ≤ H / m := by
  have h0 : 0 < H := by linarith [h.one]
  have hx : (0 : ℝ) < p := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 5) hp.1
  have hu : (p : ℝ) ^ 2 ≤ H / m := by
    refine (pow_le_pow_left₀ hx.le hp' 2).trans ?_
    rw [mul_pow, sq (H ^ _), ← Real.rpow_add h0, show (7 / 16 + 7 / 16 : ℝ) = 7 / 8 by norm_num,
      show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact h.width
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h.pos
  have ht : (longLength H m p : ℝ) ≤ H / m / (p : ℝ) ^ 2 := Nat.floor_le (by positivity)
  refine ⟨(one_le_div (by positivity)).mpr hu,?_,?_⟩
  · have e : H ≤ low H * (p : ℝ) ^ 2 := calc
      H = H ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ H ^ (3/8 + (3/8 + 3/8) : ℝ) := Real.rpow_le_rpow_of_exponent_le h.one (by norm_num)
      _ = low H * low H ^ 2 := by
        unfold low
        rw [Real.rpow_add h0, Real.rpow_add h0 (3/8 : ℝ), sq]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (Real.rpow_nonneg h0.le _) hp.2.1 2) (Real.rpow_nonneg h0.le _)
    have h' := (div_le_self h0.le hm).trans e
    exact_mod_cast ht.trans (((div_le_iff₀ (by positivity)).mpr h').trans hr.2.1)
  · rw [Nat.cast_pow, mul_comm]
    exact (le_div_iff₀ (by positivity)).mp ht

theorem square [Fact r.Prime] (h : Regime H M l m) (hp : Grid.InBand H p)
    (hq : Grid.InBand H q) (hr : Grid.InBand H r)
    (hp' : (p : ℝ) ≤ 2 * H ^ (7 / 16 : ℝ)) (hq' : (q : ℝ) ≤ 2 * H ^ (3 / 8 : ℝ))
    (hm : r.Coprime m) (hpr : r.Coprime p) (hqr : r.Coprime q) :
    Fits (H/m) M (delta H l) m r (p ^ 2) (q ^ 2) (longLength H m p) (longLength H m q) := by
  have h0 : 0 < H := by linarith [h.one]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast h.pos
  have hp0 : 0 < p := lt_of_lt_of_le (by decide : 0 < 5) hp.1
  have hq0 : 0 < q := lt_of_lt_of_le (by decide : 0 < 5) hq.1
  have ne {n : ℕ} (hn : r.Coprime n) : (n : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact (Fact.out : r.Prime).coprime_iff_not_dvd.mp hn
  obtain ⟨a,b,c⟩ := h.long hp hp' hr
  obtain ⟨e,f,g⟩ := h.long hq (hq'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h.one (by norm_num)) (by norm_num))) hr
  obtain ⟨u,v⟩ := hard_sizes h.one hm0 h.small h.lower (by positivity) (by positivity) hp' hq' a e
  exact ⟨by positivity,h.const,by unfold delta; positivity,by positivity,by positivity,
    mul_ne_zero (ne hm) (ne (hpr.pow_right 2)),mul_ne_zero (ne hm) (ne (hqr.pow_right 2)),
    b,f,c,g,u,v⟩

end Regime

end BeyondBox.CubicFourier
