module

public import BeyondBox.HyperTransfer.Tiles
public import BeyondBox.HyperTransfer.Jordan
public import BeyondBox.HyperTranslate.Persistence

/-!
# Quadratic transfer from either translated moment criterion
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.HyperTransfer

open scoped Topology

open BeyondBox.HyperTranslate

variable {q H : ℕ → ℕ} {b c z : ℝ}

theorem scaled_side (hq : Tendsto q atTop atTop)
    (hH : logScale q H b) (hb : 0 < b) (hz : 0 < z) :
    logScale q (fun n => ⌊z*H n⌋₊) b := by
  have ht := large_of_scale hq hH hb
  refine scale_of_ratio (X:=fun n => H n) hq hH ?_ ?_ hz
  · exact (ht.eventually (eventually_gt_atTop 0)).mono fun _ hn => Nat.cast_pos.mpr hn
  exact (side_ratio hz).comp ht

/-- No restriction on the multiplier sequences is needed in this direction. -/
theorem origin_of_squares (hb : 0 < b)
    (h : SquareLaw b c) : OriginLaw (fun _ _ => True) b c := by
  intro q U H K a hq hH hK ha _ A hA hratio ε hε
  let η := min 1 (ε/7)
  have he : 0 < η := lt_min zero_lt_one (by positivity)
  have he₁ : η ≤ 1 := min_le_left _ _
  have he₂ : 7 * η ≤ ε := by linarith [show η ≤ ε/7 from min_le_right _ _]
  let z := η * min 1 (A/2)
  have hz : 0 < z := mul_pos he (lt_min zero_lt_one (half_pos hA))
  let L (n : ℕ) := ⌊z*H n⌋₊
  have hL : logScale q L b := scaled_side hq hH hb hz
  filter_upwards [h q L K a hq hL hK ha η he,
    (large_of_scale hq hL hb).eventually (eventually_gt_atTop 0),
    (large_of_scale hq hH hb).eventually (eventually_gt_atTop 0),
    hratio.eventually (lt_mem_nhds (half_lt_self hA))] with n hs hl hp hr
  have hh : 0 < (H n : ℝ) := by exact_mod_cast hp
  have hu : (L n : ℝ) ≤ η * U n := by
    refine (Nat.floor_le (by positivity : 0 ≤ z*H n)).trans ?_
    unfold z
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hh).mp ((min_le_right _ _).trans hr.le)) he.le
  have hv : (L n : ℝ) ≤ η * H n :=
    (Nat.floor_le (by positivity : 0 ≤ z*H n)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right he.le (min_le_left _ _)) hh.le)
  let D := (K n : ℝ) / q n
  have hs' (x y : ℕ) :
      |window (covered (a n) (q n) (K n)) x y (L n) (L n) - D*(L n:ℝ)^2| ≤
        η * D * (L n:ℝ)^2 := by
    rw [covered_sum,mul_assoc,show D*(L n:ℝ)^2 = (K n : ℝ)*(L n:ℝ)^2/q n by
      unfold D
      ring]
    exact hs x y
  have hi := relative_tile (covered_nn _ _ _) hs' (by unfold D; positivity) le_rfl
    he.le he₁ hl (Nat.cast_nonneg (U n)) hh.le hu hv
  rw [Nat.floor_natCast,Nat.floor_natCast,covered_origin,show D*U n*H n =
    (K n : ℝ)*U n*H n/q n by unfold D; ring] at hi
  refine hi.trans ?_
  have hj := mul_le_mul_of_nonneg_right he₂
    (show 0 ≤ (K n : ℝ)*U n*H n/q n by positivity)
  convert hj using 1
  unfold D
  ring

variable {σ α s : ℝ}

/-- General reduction from either translated moment criterion. -/
theorem transfer (h : Admissible σ b)
    (hm : FourthCriterion b (1-σ*b) ∨ RowCriterion b (1-σ*b))
    (hi : Irrational α) (he : reducedExponent α = (2:ℝ)) (hs : 0 < s) :
    Tendsto (value α σ s) atTop (𝓝 s) :=
  transfer_origin
    (origin_of_squares h.bp (persistence h.bp h.b1 h.cp h.c1 hm))
    h (typeTwo_of_reduced hi he) hs

theorem eleven_tenths
    (hm : FourthCriterion (7/11) (3/10) ∨ RowCriterion (7/11) (3/10))
    (hi : Irrational α) (he : reducedExponent α = (2:ℝ)) (hs : 0 < s) :
    Tendsto (value α (11/10) s) atTop (𝓝 s) := by
  refine transfer (b:=7/11) (by constructor <;> norm_num) ?_ hi he hs
  norm_num at hm ⊢
  exact hm

theorem optimized_row (hm : RowCriterion (20/31) (9/31))
    (hi : Irrational α) (he : reducedExponent α = (2:ℝ)) (hs : 0 < s) :
    Tendsto (value α (11/10) s) atTop (𝓝 s) := by
  refine transfer (b:=20/31) (by constructor <;> norm_num) ?_ hi he hs
  right
  norm_num at hm ⊢
  exact hm

/-- Actual growth exponents of the two normalized moment thresholds. -/
theorem criterion_exponents {q H : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hh : logScale q H b) (hb : 0 < b) :
    Tendsto (fun n => log (((H n:ℝ)/q n)^2 * HyperTranslate.mass (q n) (H n) (H n)^4) /
      log (q n)) atTop (𝓝 (10*b-6)) ∧
    Tendsto (fun n => log (((H n:ℝ)/q n) * HyperTranslate.mass (q n) (H n) (H n)^2) /
      log (q n)) atTop (𝓝 (5*b-3)) := by
  have ht := large_of_scale hq hh hb
  unfold logScale at hh
  constructor
  · refine ((hh.const_mul 10).sub_const 6).congr' ?_
    filter_upwards [hq.eventually (eventually_gt_atTop 1),
      ht.eventually (eventually_gt_atTop 0)] with n hn hp
    have hl := log_pos (by exact_mod_cast hn : (1:ℝ) < q n)
    have hn' : 0 < q n := by omega
    rw [HyperTranslate.mass,log_mul (by positivity) (by positivity),log_pow,log_pow,
      log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    push_cast
    field_simp
    ring
  refine ((hh.const_mul 5).sub_const 3).congr' ?_
  filter_upwards [hq.eventually (eventually_gt_atTop 1),
    ht.eventually (eventually_gt_atTop 0)] with n hn hp
  have hl := log_pos (by exact_mod_cast hn : (1:ℝ) < q n)
  have hn' : 0 < q n := by omega
  rw [HyperTranslate.mass,log_mul (by positivity) (by positivity),log_pow,
    log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  push_cast
  field_simp
  ring

def rowGap (b : ℝ) := max (2*b-1) (2*(2*b-1)-(1-11/10*b)) - (5*b-3)

theorem optimal_gap (hb : b ≤ 20/31) :
    rowGap b = 2-3*b ∧ 2/31 ≤ rowGap b ∧ (rowGap b = 2/31 ↔ b = 20/31) := by
  rw [rowGap,max_eq_left (by linarith : 2*(2*b-1)-(1-11/10*b) ≤ 2*b-1)]
  constructor
  · ring
  constructor
  · linarith
  constructor <;> intro <;> linarith

end BeyondBox.HyperTransfer
