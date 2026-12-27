module

public import BeyondBox.CommonFrequency.Initial

/-!
# The positive-residue rectangle test at the convergent denominator
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

open Filter Real BeyondBox.MultiplierMoment

theorem digit_test : DigitTest blacklist := by
  refine ⟨blacklist_size,?_⟩
  intro s hs
  refine ⟨2*s+16,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,test_range hs] with N hN h
  intro q a hq ha hc hb hl hu t ht ht' x y hx hy
  have : NeZero q := ⟨hq.ne'⟩
  have hq' : suitable N q := ⟨hl,hu⟩
  obtain ⟨hL,hg,hR⟩ := h q hq'
  obtain ⟨hr,hr'⟩ := hR t ht ht'
  let T := t * (q:ℝ) * (N:ℝ)^(-1.1:ℝ)
  let R := ⌊T⌋₊
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have ht0 : 0 < t := by linarith
  have hr0 : 0 < R := lt_of_lt_of_le (Nat.floor_pos.mpr (one_le_rpow
    (show (1:ℝ) ≤ q by exact_mod_cast hq) (show (0:ℝ) ≤ 0.2906 by norm_num))) hr
  let W := window (row (Ioc 0 x) R a) y (0 : ZMod q)
  let M := (x:ℝ)/q*y
  have hW : |W-M| < (N:ℝ)^(1.99:ℝ)/q :=
    rectangle_small hN hq' hL hg ha hc hb hx hy hr hr'
  have hM : M ≤ 16*(N:ℝ)^(0.89:ℝ) := floor_error hq' hN hx hy
  have hT : T * M = t*(N:ℝ)^(-1.1:ℝ)*x*y := by unfold T M; field_simp
  have hT' : T * ((N:ℝ)^(1.99:ℝ)/q) ≤ 2*s*(N:ℝ)^(0.89:ℝ) := calc
    _ = t*((N:ℝ)^(-1.1:ℝ)*(N:ℝ)^(1.99:ℝ)) := by unfold T; field_simp
    _ ≤ _ := by
      rw [← rpow_add hn,show (-1.1:ℝ)+1.99=0.89 by norm_num]
      exact mul_le_mul_of_nonneg_right ht' (by positivity)
  have hrT : (R:ℝ) ≤ T := Nat.floor_le (by unfold T; positivity)
  have htr : |(R:ℝ)-T| ≤ 1 := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hrT)]
    linarith only [show T < (R:ℝ)+1 from Nat.lt_floor_add_one T]
  rw [count_initial a x y hr0,← hT]
  change |R*W-T*M| ≤ _
  have hm : 0 ≤ M := by unfold M; positivity
  rw [show (R:ℝ)*W-T*M=R*(W-M)+((R:ℝ)-T)*M by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hm,abs_of_nonneg (Nat.cast_nonneg R)]
  have h₁ := (mul_le_mul hrT hW.le (abs_nonneg _) (by unfold T; positivity)).trans hT'
  have h₂ := mul_le_mul htr hM hm zero_le_one
  linarith only [h₁,h₂]

end BeyondBox.CommonFrequency
