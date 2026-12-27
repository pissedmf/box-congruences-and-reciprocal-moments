module

public import BeyondBox.CommonFrequency.Orthogonality

/-!
# Persistence of an excess or a deficit under translations
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q : ℕ} [NeZero q] {w : ZMod q → ℝ} {m : ℝ}

def window (w : ZMod q → ℝ) (L : ℕ) (y : ZMod q) : ℝ :=
  ∑ i ∈ segmentN L, w (y + (i : ZMod q))

def variance (w : ZMod q → ℝ) (m : ℝ) (L : ℕ) : ℝ :=
  (∑ y : ZMod q, (window w L y - m * L) ^ 2) / q

omit [NeZero q] in
theorem window_mono (hw : ∀ y, 0 ≤ w y) (y : ZMod q) {i n N : ℕ} (hi : i + n ≤ N) :
    window w n (y + (i : ZMod q)) ≤ window w N y := by
  have hs : (segmentN n).image (i + ·) ⊆ segmentN N := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => w (y + (k : ZMod q))) hs
    (fun _ _ _ => hw _)
  rw [sum_image (fun _ _ _ _ e => Nat.add_left_cancel e)] at h
  simpa only [window,Nat.cast_add,add_assoc] using h

private theorem persistence_sum {j L : ℕ} {E : ℝ} (hj : j < q)
    (f : ℕ → ZMod q) (hf : ∀ i k : ℕ, f i = f k → (i : ZMod q) = k)
    (h : ∀ i ≤ j, E ≤ (window w L (f i) - m * L) ^ 2) :
    ((j : ℝ) + 1) * E ≤ (q : ℝ) * variance w m L := by
  have hi : Set.InjOn f (range (j+1)) := by
    intro i hi k hk e
    have ha := mem_range.mp hi
    have hb := mem_range.mp hk
    have he := congrArg ZMod.val (hf i k e)
    rwa [ZMod.val_natCast_of_lt (show i < q by omega),
      ZMod.val_natCast_of_lt (show k < q by omega)] at he
  have ht := sum_le_sum_of_subset_of_nonneg
    (f := fun y : ZMod q => (window w L y - m * L)^2)
    (subset_univ ((range (j+1)).image f)) (by intros; positivity)
  rw [sum_image hi] at ht
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [variance,mul_div_cancel₀ _ hq]
  refine le_trans ?_ ht
  simpa only [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one] using
    sum_le_sum (s := range (j + 1)) fun i hi => h i (Nat.le_of_lt_succ (mem_range.mp hi))

/-- A single new length works for all neighbouring translations. Taking
the inclusive range from zero through the integer part of `x` also covers
`x < 1`, without an asymptotic small-discrepancy exception. -/
theorem persistence (hw : ∀ y, 0 ≤ w y) (hm : 0 ≤ m) {L H : ℕ}
    (hL : L ≤ H) (y : ZMod q) {x E : ℝ} (hx : 0 ≤ x) (hxq : x < q)
    (hxH : x ≤ H) (he : m * x < E) (hd : E ≤ |window w L y - m * L|) :
    ∃ L' ≤ 2 * H, x * (E - m * x) ^ 2 ≤ (q : ℝ) * variance w m L' := by
  let j := ⌊x⌋₊
  have hjx : (j : ℝ) ≤ x := Nat.floor_le hx
  have hj : j < q := by exact_mod_cast hjx.trans_lt hxq
  have hjH : j ≤ H := by exact_mod_cast hjx.trans hxH
  have hb := mul_le_mul_of_nonneg_left hjx hm
  have he' := sub_pos.mpr he
  have ht := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one x).le (sq_nonneg (E - m * x))
  rcases le_abs.mp hd with h | h
  · refine ⟨L + j,by omega,ht.trans (persistence_sum hj (fun i => y - (i : ZMod q))
      (fun i k h' => sub_right_injective h') ?_)⟩
    intro i hi
    have hz := window_mono hw (y - (i : ZMod q)) (show i + L ≤ L + j by omega)
    rw [sub_add_cancel] at hz
    rw [Nat.cast_add]
    exact pow_le_pow_left₀ he'.le (by linarith) 2
  · have hn : 0 ≤ window w L y := sum_nonneg fun _ _ => hw _
    have hjL : j < L := by
      by_contra! h'
      have h'' := mul_le_mul_of_nonneg_left (show (L : ℝ) ≤ j by exact_mod_cast h') hm
      linarith
    refine ⟨L - j,by omega,ht.trans (persistence_sum hj (fun i => y + (i : ZMod q))
      (fun i k h' => add_left_cancel h') ?_)⟩
    intro i hi
    have hz := window_mono hw y (show i + (L-j) ≤ L by omega)
    rw [Nat.cast_sub hjL.le,← neg_sq (window _ _ _ - _)]
    exact pow_le_pow_left₀ he'.le (by linarith) 2

end BeyondBox.CommonFrequency
