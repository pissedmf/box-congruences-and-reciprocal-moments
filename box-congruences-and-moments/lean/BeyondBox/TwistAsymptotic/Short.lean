module

public import BeyondBox.TwistAsymptotic.Split
public import BeyondBox.TwistAsymptotic.Collision
public import Mathlib.Tactic.GCongr

/-!
# Square-part and projective-height ranges for the moving rows
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistAsymptotic

theorem quartic_abs {A B a b H : ℝ} (ha : |a| ≤ H) (hb : |b| ≤ H) :
    |b * (a ^ 3 + A * a * b ^ 2 + B * b ^ 3)| ≤ (1 + |A| + |B|) * H ^ 4 := by
  have hh := (abs_nonneg _).trans ha
  rw [abs_mul]
  calc
    _ ≤ |b| * (|a ^ 3| + |A * a * b ^ 2| + |B * b ^ 3|) :=
      mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)) (abs_nonneg _)
    _ ≤ H * (H ^ 3 + |A| * H * H ^ 2 + |B| * H ^ 3) := by
      simp only [abs_mul, abs_pow]
      gcongr
    _ = _ := by ring

theorem multiplier_range {α d m U W : ℝ} (hd : 0 < d) (hw : 0 ≤ W)
    (h : d * m ^ 2 ≤ W * (U * d ^ (1 / 4 + 2 * α)) ^ 4) :
    m ≤ Real.sqrt W * U ^ 2 * d ^ (4 * α) := by
  have he : (d ^ (1 / 4 + 2 * α)) ^ 4 = d * (d ^ (4 * α)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_mul_natCast hd.le,
      show (1 / 4 + 2 * α) * (4 : ℕ) = 1 + 4 * α * (2 : ℕ) by push_cast; ring,
      Real.rpow_add hd, Real.rpow_one]
  have hsq : d * m ^ 2 ≤ d * (Real.sqrt W * U ^ 2 * d ^ (4 * α)) ^ 2 := by
    refine h.trans (le_of_eq ?_)
    rw [mul_pow, he, mul_pow, mul_pow (Real.sqrt W), Real.sq_sqrt hw]
    ring
  have hpow := (mul_le_mul_iff_right₀ hd).mp hsq
  exact le_of_sq_le_sq hpow (by positivity)

theorem rawQ_abs {A B : ℤ} {x : ℚ} {H : ℝ} (h : naive x ≤ H) :
    |(rawQ A B x : ℝ)| ≤ (1 + |(A : ℝ)| + |(B : ℝ)|) * H ^ 4 := by
  obtain ⟨ha, hb⟩ := max_le_iff.mp h
  unfold rawQ
  push_cast
  exact quartic_abs ha (by rwa [abs_of_nonneg (Nat.cast_nonneg _)])

/-- On the actual moving row the two exponents needed to sum surface
counts follow just from the lower canonical-height comparison. -/
theorem point_shortRange {A B : ℤ} {height : ℕ → ℚ → ℝ} {C α : ℝ}
    (g : HeightData A B height C) (hα : 0 < α) :
    ShortRange A B positiveTwists (pointRows A B height C α) α := by
  let U := Real.exp (2 * C)
  let W := 1 + |(A : ℝ)| + |(B : ℝ)|
  let V := Real.sqrt W * U ^ 2
  have hu : 0 < U := Real.exp_pos _
  have hw : 0 < W := by unfold W; positivity
  have hv : 0 < V := by unfold V; positivity
  refine ⟨U, V, hu, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
  let M := V * X ^ (4 * α)
  refine ⟨{
    a := Rat.num
    b := fun x => x.den
    m := fun x => squarePart (rawQ A B x)
    M := Ioc 0 ⌊M⌋₊
    card := by
      rw [Nat.card_Ioc, Nat.sub_zero]
      exact Nat.floor_le (show 0 ≤ M by unfold M; positivity)
    nz := fun _ hk => (mem_Ioc.mp hk).1.ne'
    rep := ?_
  }⟩
  intro d hd x hx
  obtain ⟨hp, hdx, _⟩ := positiveTwists_mem.mp hd
  obtain ⟨hm, he⟩ := point_squarePart g hd hx
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hp
  have hb := qualify_naive g hd ((pointRows_mem g hd).mp hx)
  have hrep : naive x ≤ U * X ^ (1 / 4 + 2 * α) :=
    hb.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hd'.le hdx (by positivity)) hu.le)
  obtain ⟨ha, hc⟩ := max_le_iff.mp hrep
  have hq : (d : ℝ) * (squarePart (rawQ A B x) : ℝ) ^ 2 ≤ W * (U * (d : ℝ) ^ (1 / 4 + 2 * α)) ^ 4 := by
    have he' : (rawQ A B x : ℝ) = (d : ℝ) * (squarePart (rawQ A B x) : ℝ) ^ 2 := by
      exact_mod_cast he
    rw [← he']
    exact (le_abs_self _).trans (rawQ_abs hb)
  have hsize : (squarePart (rawQ A B x) : ℝ) ≤ M :=
    (multiplier_range hd' hw.le hq).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd'.le hdx (by positivity)) hv.le)
  refine ⟨mem_Ioc.mpr ⟨hm, (Nat.le_floor_iff' hm.ne').mpr hsize⟩, ?_, ?_, ha, ?_, ?_⟩
  · exact_mod_cast x.den_ne_zero
  · simpa using (Rat.num_div_den x).symm
  · simpa using hc
  · rw [Int.cast_natCast, ← rawQ_chart]
    exact_mod_cast he

end BeyondBox.TwistAsymptotic
