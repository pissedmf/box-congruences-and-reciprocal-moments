module

public import BeyondBox.HyperTranslate.Rows
public import BeyondBox.HyperCompletion.Mean

/-!
# The uniform one-coordinate estimate for every positive modulus
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Size (segmentN segment_card)
open HyperCompletion

variable {q Q x U H K g : ℕ} {a : ℤ} {L : ℕ → ℝ}

theorem one_target [NeZero q] (z : ZMod q) :
    (∑ r ∈ segmentN q, if z = (r:ZMod q) then (1:ℝ) else 0) = 1 := by
  rw [← sum_segment (fun r : ZMod q => if z = r then (1:ℝ) else 0)]
  simp

theorem all_targets [NeZero q] (a : ℤ) (x y U H : ℕ) :
    delta a q U H q x y = 0 := by
  rw [delta, rectSum_eq, zCount, sum_comm]
  simp_rw [sum_comm (s:=segmentN q) (t:=segmentN H)]
  simp only [one_target, sum_const, nsmul_eq_mul, segment_card, mul_one, mass, sub_self]

theorem price_basic (hg : 0 < g) (q U H K : ℕ) :
    mass q U H / g^2 + mass q U H ^ 2/(K*g) ≤ mass q U H + mass q U H ^ 2/K := by
  have h₁ : (1:ℝ) ≤ g := by exact_mod_cast hg
  have h₂ : 0 ≤ mass q U H := mass_nonneg _ _ _
  rw [← div_div]
  exact add_le_add (div_le_self h₂ (one_le_pow₀ h₁)) (div_le_self (by positivity) h₁)

theorem bias_square (hq : 0 < q) (hk : 0 < K) (hH : H ≤ q) (hu : K ≤ U) :
    (mass q U H/K + (H:ℝ)/q)^2 ≤ 4 * (mass q U H + mass q U H ^ 2 / K) := by
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hu' : (1:ℝ) ≤ U := hk'.trans (Nat.cast_le.mpr hu)
  have h₁ : (H:ℝ) / q ≤ mass q U H := by
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) hu') (by positivity)
  have h₂ : (H:ℝ) / q ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hH)
  have h₃ : ((H:ℝ)/q)^2 ≤ mass q U H :=
    (show ((H:ℝ)/q)^2 ≤ (H:ℝ)/q by
      rw [sq]
      exact mul_le_of_le_one_right (by positivity) h₂).trans h₁
  have h₄ : (mass q U H/K)^2 ≤ mass q U H ^ 2 / K := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (le_self_pow₀ hk' (by decide))
  linarith only [h₃,h₄, sq_nonneg (mass q U H/K - (H:ℝ)/q), sq_nonneg (mass q U H/K),
    sq_nonneg ((H:ℝ)/q)]

def rowConstant (L : ℕ → ℝ) (q : ℕ) :=
  2 * (q.divisors.card:ℝ)^2 * (envelope budget q * (rowLoss L q * 2) + 4)

theorem rowConstant_subpower (hl : Subpower L) : Subpower (rowConstant L) :=
  ((Subpower.const (c:=2) (by norm_num)).mul (subpower_tau.pow 2)).mul
    ((subpower_budget.envelope.mul ((rowLoss_subpower hl).mul
      (Subpower.const (c:=2) (by norm_num)))).add (Subpower.const (c:=4) (by norm_num)))

/-- The first side can differ from the length of the second side.
This formulation includes both squares and origin rectangles. -/
theorem row_variance (hl : Subpower L) (h : BoxBound L)
    (ha : IsCoprime a (q:ℤ)) (hk : 0 < K) (hu : K ≤ U)
    (hU : U ≤ q) (hh : 0 < H) (hH : H ≤ q) (x : ℕ) :
    row a q U H K x / q ≤ rowConstant L q * (mass q U H + mass q U H ^ 2/K) := by
  have hq := hk.trans_le (hu.trans hU)
  have : NeZero q := ⟨hq.ne'⟩
  have hm := mass_nonneg q U H
  have hl' := (rowLoss_subpower hl).pos hq
  have hb := subpower_budget.envelope.pos hq
  rcases (hu.trans hU).eq_or_lt with hK | hK
  · subst K
    have hr := (rowConstant_subpower hl).pos hq
    simp only [row, all_targets, zero_pow (by decide : 2 ≠ 0), sum_const_zero, zero_div]
    positivity
  have hd (g : ℕ) (hg : g ∈ rowGroups q K) [NeZero (q/g)] (i : ℕ) (_ : i ∈ levels (q/g)) :
      rowBlock a x U H K g (q/g) (2^i) ≤
        rowLoss L q * 2 * (mass q U H + mass q U H ^ 2/K) := by
    have d := group_data ha hK hu hU hh hg
    exact (uniform_row_block hl h d (by positivity) x).trans
      (mul_le_mul_of_nonneg_left (price_basic d.group_pos q U H K) (by positivity))
  refine (row_from_blocks ha hk hK hu hU hh (by positivity) hd).trans ?_
  have hg := bias_square hq hk hH hu
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hg) (by positivity)) ?_
  unfold rowConstant
  exact le_of_eq (by ring)

theorem fixed_coordinate (bh : BH) :
    ∃ L, Subpower L ∧ ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q:ℤ) →
    ∀ H K : ℕ, 0 < K → K ≤ H → H ≤ q → ∀ x : ℕ,
      row a q H H K x / q ≤ L q * (mass q H H + mass q H H ^ 2/K) := by
  obtain ⟨L,hl,h⟩ := bh
  exact ⟨rowConstant L, rowConstant_subpower hl, fun _ _ ha _ _ hk hu hH =>
    row_variance hl h ha hk hu hH (hk.trans_le hu) hH⟩

end BeyondBox.HyperTranslate
