module

public import BeyondBox.CrossLarge.Fibres

/-!
# Reduction to the primitive coordinates and the content cutoff
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.CrossBase BeyondBox.CrossOutput BeyondBox.GranvilleTwists
open scoped Classical

namespace BeyondBox.CrossLarge


variable {A B : ℤ} {P : ℕ} {s : Scale} {y : Entry}

def cubic (A B : ℤ) (v : Row) := TwistAsymptotic.binary A B v.1 v.2

def quartic (A B : ℤ) (v : Row) := TwistKummer.binary A B v.1 v.2

theorem cubic_factor (A B : ℤ) (y : Entry) :
    G A B y.1 y.2 = (content y:ℤ)^3 * cubic A B (reduced y) := by
  change TwistAsymptotic.binary A B (addr y).1 (addr y).2 = _
  rw [← (recover y).1, ← (recover y).2]
  unfold cubic TwistAsymptotic.binary
  push_cast
  ring

theorem cubic_dvd (hy : Ready A B P s y) :
    (y.1.q:ℤ)^2 ∣ cubic A B (reduced y) := by
  have hc : Nat.Coprime y.1.q (content y) :=
    hy.2.qcop.of_dvd_right (Nat.gcd_dvd_right _ _)
  have hu : IsCoprime ((y.1.q:ℤ)^2) ((content y:ℤ)^3) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa only [Int.natAbs_natCast, Int.natAbs_pow] using (hc.pow_left 2).pow_right 3
  apply hu.dvd_of_dvd_mul_left
  rw [← cubic_factor]
  exact G_dvd hy.1 hy.2.toTest

theorem content_upper (hy : Ready A B P s y) :
    (content y:ℝ) ≤ C A B * (s.H / s.t^300) := by
  have ht := zero_lt_one.trans_le s.start
  have hq : s.t^900 ≤ (y.1.q:ℝ)^2 := by
    refine (pow_le_pow_right₀ s.start (show 900 ≤ 500 * 2 by decide)).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (s.r.trans hy.1.q) _
  have hd : (content y:ℤ)^3 * (y.1.q:ℤ)^2 ∣ G A B y.1 y.2 := by
    rw [cubic_factor]
    exact mul_dvd_mul_left _ (cubic_dvd hy)
  have hqg : (content y:ℝ)^3 * (y.1.q:ℝ)^2 ≤ (G A B y.1 y.2:ℝ) := by
    exact_mod_cast Int.le_of_dvd (G_pos hy.1 hy.2.toInBox) hd
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  apply (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg (C_pos A B).le (H_pos s).le)
    (by decide : 3 ≠ 0)).mp
  rw [mul_pow, ← pow_mul]
  exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans (hqg.trans (G_le hy))

theorem quartic_ne (hy : Ready A B P s y) : quartic A B (reduced y) ≠ 0 := by
  have hb := reduced_pos hy
  refine mul_ne_zero (by exact_mod_cast hb.ne' : ((reduced y).2:ℤ) ≠ 0) ?_
  change cubic A B (reduced y) ≠ 0
  intro he
  exact (G_pos hy.1 hy.2.toInBox).ne' (by rw [cubic_factor,he,mul_zero])

theorem part_lower (hy : Ready A B P s y) :
    s.R ≤ (squarePart (quartic A B (reduced y)):ℝ) := by
  have hv := quartic_ne hy
  refine hy.1.q.trans (Nat.cast_le.mpr (Nat.le_of_dvd (part_pos hv)
    ((sq_dvd_iff hv _).mp ?_)))
  exact dvd_mul_of_dvd_right (cubic_dvd hy) _

theorem part_large (hy : Ready A B P s y) (hs : BigSquare A B s y) :
    s.W * s.R * s.t^5 ≤ (squarePart (quartic A B (reduced y)):ℝ) := by
  obtain ⟨hcop,p,_,hp,hd⟩ := hs
  have hg : content y = 1 := hcop
  have hw : reduced y = addr y := by simp [reduced,hg]
  have hv := quartic_ne hy
  have hq : ((y.2.2 * y.1.q * p : ℕ):ℤ)^2 ∣ quartic A B (reduced y) := by
    rw [hw]
    change _ ∣ ((b y.1 y.2):ℤ) * G A B y.1 y.2
    rw [b, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, mul_assoc,
      mul_comm (y.1.q:ℤ), mul_pow]
    exact mul_dvd_mul (dvd_mul_left _ _) hd
  have ltq : y.2.2 * y.1.q * p ≤ squarePart (quartic A B (reduced y)) :=
    Nat.le_of_dvd (part_pos hv) ((sq_dvd_iff hv _).mp hq)
  have h : ((y.2.2:ℝ) * y.1.q * p) ≤ (squarePart (quartic A B (reduced y)):ℝ) := by
    exact_mod_cast ltq
  have ht := zero_lt_one.trans_le s.start
  refine le_trans (mul_le_mul ?_ hp.le (by positivity) (by positivity)) h
  exact mul_le_mul hy.2.u hy.1.q (R_pos s).le (Nat.cast_nonneg _)

end BeyondBox.CrossLarge
