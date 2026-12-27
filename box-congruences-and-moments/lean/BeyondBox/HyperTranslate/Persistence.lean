module

public import BeyondBox.HyperTranslate.Counting

/-!
# Finite persistence inequalities for fourth and row moments
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

variable {q U H K x y z w e d : ℕ} {s : Bool} {t : ℝ} {a : ℤ}

theorem shifted_le (hs : (d:ℝ) ≤ t*H) (ht : t ≤ 1) (s : Bool) :
    (shiftLen s H d:ℝ) ≤ 2*H := by
  have hd : d ≤ H := by exact_mod_cast hs.trans (mul_le_of_le_one_left (by positivity) ht)
  have he : shiftLen s H d ≤ 2*H := by unfold shiftLen; split <;> omega
  exact_mod_cast he

theorem sum_nearby (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) {L : ℝ}
    (h : ∀ j ∈ nearby q x d s, L ≤ f j) (hd : d < q) :
    ((d:ℝ)+1)*L ≤ ∑ j ∈ range q, f j := by
  have : NeZero q := ⟨by omega⟩
  calc
    _ = ∑ _ ∈ nearby q x d s, L := by simp [nearby_card hd]
    _ ≤ ∑ j ∈ nearby q x d s, f j := sum_le_sum h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (nearby_subset _ _ _) (fun j _ _ => hf j)

theorem row_lower (ht : 0 < t) (ht' : t ≤ 1) (hq : H < q)
    (he : (e:ℝ) ≤ t*U) (h : excess s t (mass q U H) (delta a q U H K x y)) :
    t^3 * (H * mass q U H ^ 2) ≤
      row a q (shiftLen s U e) (shiftLen s H (stepSize t H)) K x := by
  have : NeZero q := ⟨by omega⟩
  let d := stepSize t H
  have hd := (stepSize_bound ht.le ht' H).trans_lt hq
  have hd' : t*H ≤ (d:ℝ)+1 := (Nat.lt_floor_add_one _).le
  unfold row
  calc
    _ = t*H * (t*mass q U H)^2 := by ring
    _ ≤ ((d:ℝ)+1) * (t*mass q U H)^2 :=
      mul_le_mul_of_nonneg_right hd' (sq_nonneg _)
    _ ≤ _ := by
      refine sum_nearby (s:=s) (x:=y) _ (fun j => sq_nonneg _) ?_ hd
      intro j hj
      have hg := nearby_large he (stepSize_le ht.le H) ht' h (fromStart.self q x e s) (mem_nearby hj)
      exact (sq_le_sq.mpr ((abs_of_nonneg (mul_nonneg ht.le (mass_nonneg _ _ _))).trans_le hg))

theorem fourth_lower (ht : 0 < t) (ht' : t ≤ 1) (hq : H < q)
    (h : excess s t (mass q H H) (delta a q H H K x y)) :
    t^6 * ((H:ℝ)^2 * mass q H H ^ 4) ≤
      fourth a q (shiftLen s H (stepSize t H)) K := by
  have : NeZero q := ⟨by omega⟩
  let d := stepSize t H
  have hd := (stepSize_bound ht.le ht' H).trans_lt hq
  have hd' : t*H ≤ (d:ℝ)+1 := (Nat.lt_floor_add_one _).le
  unfold fourth
  calc
    _ = (t*H)^2 * (t*mass q H H)^4 := by ring
    _ ≤ ((d:ℝ)+1) ^ 2 * (t*mass q H H)^4 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd' _) (by positivity)
    _ = ((d:ℝ)+1) * (((d:ℝ)+1) * (t*mass q H H)^4) := by ring
    _ ≤ _ := by
      refine sum_nearby (s:=s) (x:=x) _ (fun _ => sum_nonneg fun _ _ => by positivity) ?_ hd
      intro i hi
      refine sum_nearby (s:=s) (x:=y) _ (fun _ => by positivity) ?_ hd
      intro j hj
      have hg := nearby_large (stepSize_le ht.le H) (stepSize_le ht.le H)
        ht' h (mem_nearby hi) (mem_nearby hj)
      simpa only [Even.pow_abs (by decide : Even 4)] using
        pow_le_pow_left₀ (mul_nonneg ht.le (mass_nonneg _ _ _)) hg 4

theorem row_exclusion (ht : 0 < t) (ht' : t < 1) (hu : 0 < U) (hh : 0 < H) (hq : H < q)
    (he : (e:ℝ) ≤ t*U)
    (h : row a q (shiftLen s U e) (shiftLen s H (stepSize t H)) K x ≤
      (t^3 / 64) * ((shiftLen s H (stepSize t H) : ℝ) *
        mass q (shiftLen s U e) (shiftLen s H (stepSize t H)) ^ 2)) :
    ¬excess s t (mass q U H) (delta a q U H K x y) := by
  intro hbad
  have hle := (row_lower ht ht'.le hq he hbad).trans h
  have hm := mass_shift he (stepSize_le ht.le H) ht'.le q s
  have hs := shifted_le (stepSize_le ht.le H) ht'.le s
  have hg := mul_le_mul hs (pow_le_pow_left₀ (mass_nonneg _ _ _) hm 2) (sq_nonneg _) (by positivity)
  have hh' := hle.trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have hp : 0 < t^3 * (H * mass q U H ^ 2) := by
    have : 0 < q := hh.trans hq
    unfold mass
    positivity
  linarith

theorem fourth_exclusion (ht : 0 < t) (ht' : t < 1) (hh : 0 < H) (hq : H < q)
    (h : fourth a q (shiftLen s H (stepSize t H)) K ≤
      (t^6 / 2048) * ((shiftLen s H (stepSize t H) : ℝ)^2 *
        mass q (shiftLen s H (stepSize t H)) (shiftLen s H (stepSize t H)) ^ 4)) :
    ¬excess s t (mass q H H) (delta a q H H K x y) := by
  intro hbad
  have hle := (fourth_lower ht ht'.le hq hbad).trans h
  have hm := mass_shift (stepSize_le ht.le H) (stepSize_le ht.le H) ht'.le q s
  have hs := shifted_le (stepSize_le ht.le H) ht'.le s
  have hg := mul_le_mul (pow_le_pow_left₀ (by positivity) hs 2)
    (pow_le_pow_left₀ (mass_nonneg _ _ _) hm 4) (by positivity) (by positivity)
  have hh' := hle.trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have hp : 0 < t^6 * ((H:ℝ)^2 * mass q H H ^ 4) := by
    have : 0 < q := hh.trans hq
    unfold mass
    positivity
  linarith

theorem unscale {ε : ℝ} (hK : 0 < K) (ht : 4*t ≤ ε)
    (hl : ¬excess false t (mass q U H) (delta a q U H K x y))
    (hu : ¬excess true t (mass q U H) (delta a q U H K x y)) :
    |rectSum a q U H K x y - (K:ℝ)*U*H/q| ≤ ε*((K:ℝ)*U*H/q) := by
  have he : (K:ℝ)*U*H/q = (K:ℝ)*mass q U H := by unfold mass; ring
  have hf : rectSum a q U H K x y - (K:ℝ)*mass q U H = (K:ℝ)*delta a q U H K x y := by
    rw [delta, mul_sub, mul_div_cancel₀ _ (by positivity : (K:ℝ) ≠ 0)]
  rw [he, hf, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_left_comm ε]
  simp only [excess, Bool.false_eq_true, ↓reduceIte, not_lt] at hl hu
  exact mul_le_mul_of_nonneg_left
    ((abs_le.mpr ⟨hl, hu⟩).trans (mul_le_mul_of_nonneg_right ht (mass_nonneg _ _ _)))
    (Nat.cast_nonneg _)



open Filter
open scoped Topology

variable {b c : ℝ}

/-- Either proposed criterion implies the uniform asymptotic for every translated square.
The proof needs the criterion at both slightly larger and slightly smaller sides. -/
theorem persistence (hb : 0 < b) (hb' : b < 1) (hc : 0 < c) (_hc' : c < 1)
    (h : FourthCriterion b c ∨ RowCriterion b c) : SquareLaw b c := by
  intro q H K a hq hh hk ha ε hε
  let t := min (ε/4) (1/2)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht' : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have htε : 4*t ≤ ε := by linarith [show t ≤ ε/4 from min_le_left _ _]
  have hg := hh.grow hq hb
  have hpos := hg.eventually (eventually_gt_atTop 0)
  have hlt := hh.lt hq hb'
  have good (s : Bool) : ∀ᶠ n in atTop, ∀ x y : ℕ,
      ¬excess s t (mass (q n) (H n) (H n))
        (delta (a n) (q n) (H n) (H n) (K n) x y) := by
    let H' := fun n => shiftLen s (H n) (stepSize t (H n))
    obtain ⟨A, hA, r⟩ := shift_ratio s ht ht' hg
    have hh' : logScale q H' b := hh.ratio hq hA r
    rcases h with hf | hr
    · filter_upwards [hpos, hlt, hf q H' K a hq hh' hk ha (t^6/2048) (by positivity)]
        with n hn hqn hm
      exact fun _ _ => fourth_exclusion ht ht' hn hqn hm
    · filter_upwards [hpos, hlt, hr q H' K a hq hh' hk ha (t^3/64) (by positivity)]
        with n hn hqn hm
      exact fun x _ => row_exclusion ht ht' hn hn hqn (stepSize_le ht.le _) (hm x)
  filter_upwards [good false, good true, (hk.grow hq hc).eventually (eventually_gt_atTop 0)]
    with n hlo hhi hK
  intro x y
  simpa only [squareSum, sq, ← mul_assoc] using unscale hK htε (hlo x y) (hhi x y)

end BeyondBox.HyperTranslate
