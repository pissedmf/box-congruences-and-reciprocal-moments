module

public import BeyondBox.PellGaps.Shape
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A tunable initial ratio from the two triple-angle factors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

open Real

namespace Orbit
variable (P : Orbit)

theorem X_lower (t : ℕ) : (t : ℤ) + 1 ≤ P.X t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [P.X_add, P.X_one, P.Y_one]
    have hu := P.hx
    have hd := mul_nonneg P.d_pos.le (mul_nonneg (P.Y_nonneg t) P.hy.le)
    have hx := P.X_pos t
    push_cast
    nlinarith

theorem large_odd_X (B : ℝ) : ∃ t : ℕ, Odd t ∧ B < P.X t := by
  obtain ⟨n,hn⟩ := exists_nat_gt B
  have h : (n : ℤ) ≤ P.X (2*n+1) := by have := P.X_lower (2*n+1); omega
  exact ⟨_, ⟨n,rfl⟩, hn.trans_le (by exact_mod_cast h)⟩

end Orbit

/-- The seed can be moved to any odd multiple of its base index. -/
structure Seed (F : Shape) where
  base : ℕ
  odd : Odd base
  r : ℤ
  s : ℤ
  hr : 0 < r
  hs : 0 < s
  hx : r ∣ F.P.X base
  hy : F.b * s ∣ F.P.Y base

def Seed.center {F : Shape} (A : Seed F) : ℝ :=
  log F.a + log F.b + log F.P.s + 2 * (log A.s - log A.r)

theorem choose_step {c u δ : ℝ} (hc : c ≤ 0) (hu : 0 < u) (hu' : u ≤ δ) :
    ∃ i : ℕ, δ ≤ c + i*u ∧ c + i*u ≤ 2*δ := by
  have hd := hu.trans_le hu'
  let x := (δ-c)/u
  have hx : 0 ≤ x := div_nonneg (by linarith) hu.le
  have h₁ : δ - c ≤ (⌈x⌉₊ : ℝ) * u := (div_le_iff₀ hu).mp (Nat.le_ceil x)
  have h₂ := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hx) hu
  have h₃ : x * u = δ-c := div_mul_cancel₀ _ hu.ne'
  refine ⟨⌈x⌉₊, ?_, ?_⟩ <;> linarith

theorem step_bounds {x δ : ℝ} (hx : 2 < x) (hd : 0 < δ) (hx' : 4 / δ < x) :
    0 < 2 * (log (4*x^2-1) - log (4*x^2-3)) ∧
    2 * (log (4*x^2-1) - log (4*x^2-3)) ≤ δ := by
  have hr : 0 < 4*x^2-3 := by nlinarith
  have hs : 0 < 4*x^2-1 := by nlinarith
  constructor
  · exact mul_pos two_pos (sub_pos.mpr (log_lt_log hr (by linarith)))
  · rw [← log_div hs.ne' hr.ne']
    have hv := log_le_sub_one_of_pos (div_pos hs hr)
    have hi : 4 / (4*x^2-3) ≤ δ := by
      rw [div_le_iff₀ hr]
      have hh := (div_lt_iff₀ hd).mp hx'
      nlinarith [mul_lt_mul_of_pos_left (show x < 4*x^2-3 by nlinarith) hd]
    calc
      _ ≤ 2 * ((4*x^2-1)/(4*x^2-3) - 1) := by linarith
      _ = 4 / (4*x^2-3) := by field_simp; ring
      _ ≤ δ := hi

namespace Shape
variable (F : Shape)

/-- A single seed works for all subsequent prime sets. -/
theorem seed {δ : ℝ} (hδ : 0 < δ) : ∃ A : Seed F, δ ≤ A.center ∧ A.center ≤ 2*δ := by
  have ha := Int.cast_pos (R := ℝ) |>.mpr F.ha
  have hb := Int.cast_pos (R := ℝ) |>.mpr F.hb
  have hs := F.P.s_pos
  obtain ⟨t,ht,hx⟩ := F.P.large_odd_X (max (2 : ℝ) (max (4/δ) (F.a * (F.b : ℝ) * F.P.s)))
  obtain ⟨hx₂,hx'⟩ := max_lt_iff.mp hx
  obtain ⟨hx₄,hxA⟩ := max_lt_iff.mp hx'
  let x := F.P.X t
  have hxpos := F.P.X_pos t
  let r := 4*x^2-3
  let s := 4*x^2-1
  have hr : 0 < r := by unfold r x; nlinarith
  have hs' : 0 < s := by unfold s x; nlinarith
  have hro : Odd r := ⟨2*x^2-2,by unfold r; ring⟩
  have hso : Odd s := ⟨2*x^2-1,by unfold s; ring⟩
  have hstep : 0 < 2 * (log s - log r) ∧ 2 * (log s - log r) ≤ δ := by
    unfold r s x
    push_cast
    exact step_bounds hx₂ hδ hx₄
  have hc : log F.a + log F.b + log F.P.s - 2 * log x ≤ 0 := by
    rw [← log_mul ha.ne' hb.ne', ← log_mul (by positivity) hs.ne', sub_nonpos]
    have hi : log ((F.a : ℝ)*F.b*F.P.s) ≤ log ((x : ℝ)^2) :=
      log_le_log (by positivity) (by unfold x; nlinarith)
    simpa only [log_pow, Nat.cast_ofNat] using hi
  obtain ⟨i,hi,hi'⟩ := choose_step hc hstep.1 hstep.2
  have hX : F.P.X (3*t) = x*r := F.P.X_triple t
  have hY : F.P.Y (3*t) = F.P.Y t*s := F.P.Y_triple t
  obtain ⟨n,hn,hxn,hyn⟩ := F.P.lift_both ((show Odd (3 : ℕ) from ⟨1,rfl⟩).mul ht)
    (r := r) (s := s) (by rw [hX]; exact dvd_mul_left _ _)
    (by rw [hY]; exact dvd_mul_left _ _) hr hs' hro hso i
  have hxdiv : x * r^i ∣ F.P.X n := by
    exact (mul_dvd_mul_right (show x ∣ F.P.X (3*t) by rw [hX]; exact dvd_mul_right _ _) _).trans hxn
  have hydiv : F.b * s^i ∣ F.P.Y n := by
    exact (mul_dvd_mul_right (F.dvd_Y ((show Odd (3 : ℕ) from ⟨1,rfl⟩).mul ht)) _).trans hyn
  let A : Seed F := ⟨n,hn,x*r^i,s^i,mul_pos hxpos (pow_pos hr _),pow_pos hs' _,hxdiv,hydiv⟩
  refine ⟨A,?_⟩
  have he : A.center = log F.a + log F.b + log F.P.s - 2 * log x +
      i * (2 * (log s - log r)) := by
    unfold Seed.center
    simp only [A, Int.cast_mul, Int.cast_pow]
    rw [log_mul (Int.cast_pos.mpr hxpos).ne' (by positivity), log_pow, log_pow]
    ring
  rw [he]
  exact ⟨hi,hi'⟩

end Shape
end BeyondBox.PellGaps
