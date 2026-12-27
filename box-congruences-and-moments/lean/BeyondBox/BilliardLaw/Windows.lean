module

public import BeyondBox.BilliardLaw.Balanced
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.LinearCombination

/-!
# Rational windows at a fixed scale
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

def center (p : ℕ × ℕ) : ℝ := p.1 / (p.2 : ℝ)

def radius (i : ℕ) (t : ℝ) : ℝ := t / X i ^ 2

def window (i : ℕ) (t : ℝ) (p : ℕ × ℕ) : Set ℝ :=
  Set.Icc (center p - radius i t) (center p + radius i t)

theorem mem_window {i : ℕ} {t x : ℝ} {p : ℕ × ℕ} :
    x ∈ window i t p ↔ |x - center p| ≤ radius i t := by
  rw [window, Set.mem_Icc, abs_le]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

structure Reduced (i : ℕ) (p : ℕ × ℕ) : Prop where
  num : Balanced i p.1
  den : Balanced i p.2
  cop : p.1.Coprime p.2

theorem reduced_of_pair {i : ℕ} {B : Finset ℕ} (hB : ∀ n ∈ B, Balanced i n)
    {p : ℕ × ℕ} (hp : p ∈ goodPairs B) : Reduced i p :=
  ⟨hB _ (goodPairs_spec hp).1, hB _ (goodPairs_spec hp).2.1, (goodPairs_spec hp).2.2⟩

def determinant (p q : ℕ × ℕ) : ℤ := p.2 * (q.1 : ℤ) - p.1 * (q.2 : ℤ)

theorem Reduced.eq_of_zero {i j : ℕ} {p q : ℕ × ℕ} (hp : Reduced i p) (hq : Reduced j q)
    (he : determinant p q = 0) : p = q := by
  have he' : p.2 * q.1 = p.1 * q.2 := by exact_mod_cast sub_eq_zero.mp he
  have h₁ : p.2 ∣ q.2 := hp.cop.symm.dvd_of_dvd_mul_left
    ⟨q.1, he'.symm⟩
  have h₂ : q.2 ∣ p.2 := hq.cop.symm.dvd_of_dvd_mul_right
    ⟨p.1, he'.trans (mul_comm _ _)⟩
  have h := Nat.dvd_antisymm h₁ h₂
  rw [h, mul_comm q.2 q.1] at he'
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hq.den.pos he'.symm) h

theorem Reduced.close {i j : ℕ} {p q : ℕ × ℕ} (hp : Reduced i p) (hq : Reduced j q)
    {t u : ℝ} (hij : i ≤ j) (hu : 0 < u) (hut : u ≤ t)
    (h : (window i t p ∩ window j u q).Nonempty) :
    |(determinant p q : ℝ)| * X i ≤ 8 * t * X j := by
  obtain ⟨x,h₁,h₂⟩ := h
  have hi := X_pos i
  have hj := X_pos j
  have hn : 0 < (p.2 : ℝ) := by exact_mod_cast hp.den.pos
  have hs : 0 < (q.2 : ℝ) := by exact_mod_cast hq.den.pos
  have htu : radius j u ≤ radius i t := by
    unfold radius
    exact (div_le_div_of_nonneg_right hut (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (hu.trans_le hut).le (by positivity)
        (pow_le_pow_left₀ hi.le (X_mono hij) _))
  rw [mem_window] at h₁ h₂
  have h₃ : |center q - center p| ≤ 2 * radius i t := by
    have h' := abs_sub_le (center q) x (center p)
    rw [abs_sub_comm (center q) x] at h'
    linarith
  have h₄ : |(determinant p q : ℝ)| =
      (p.2 : ℝ) * q.2 * |center q - center p| := by
    rw [← abs_of_pos (mul_pos hn hs), ← abs_mul]
    congr 1
    unfold determinant center
    push_cast
    field_simp
  have h₅ := mul_le_mul hp.den.bounds.2 hq.den.bounds.2 hs.le (by positivity)
  have h₆ := mul_le_mul h₅ h₃ (abs_nonneg _) (by positivity)
  rw [h₄]
  refine (mul_le_mul_of_nonneg_right h₆ hi.le).trans ?_
  unfold radius
  have ht := hu.trans_le hut
  field_simp
  norm_num

theorem det_nonzero {p q : ℕ × ℕ} (h : determinant p q ≠ 0) :
    1 ≤ |(determinant p q : ℝ)| := by
  have : 1 ≤ |determinant p q| := by rw [abs_eq_max_neg]; omega
  exact_mod_cast this

theorem Reduced.disjoint {i : ℕ} {p q : ℕ × ℕ} (hp : Reduced i p) (hq : Reduced i q)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/100) (hne : p ≠ q) :
    Disjoint (window i t p) (window i t q) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra he
  have hc := hp.close hq le_rfl ht le_rfl (Set.ne_empty_iff_nonempty.mp he)
  have hl := le_of_mul_le_mul_right hc (X_pos i)
  have hm : 1 ≤ |(determinant p q : ℝ)| := by
    exact det_nonzero (show determinant p q ≠ 0 from fun h => hne (hp.eq_of_zero hq h))
  linarith

end BeyondBox.BilliardLaw
