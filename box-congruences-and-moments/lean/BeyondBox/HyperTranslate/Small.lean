module

public import BeyondBox.HyperTranslate.SpacingMass
public import BeyondBox.HyperCompletion.Expand

/-!
# Pointwise cancellation in the sum of the distinct dilates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Size (segmentN)
open Pairs.Targets (progression char)
open HyperCompletion

variable {Q m q x U g M H K : ℕ} [NeZero Q] [NeZero m] {a : ℤ} {L : ℕ → ℝ}

omit [NeZero Q] [NeZero m] in
theorem smaller_coprime (ha : IsCoprime a (Q:ℤ)) (h : m ∣ Q) :
    IsCoprime a (m:ℤ) := ha.of_isCoprime_of_dvd_right (by exact_mod_cast h)

omit [NeZero Q] [NeZero m] in
theorem unitsIn_subset (h : m ∣ Q) (x U g : ℕ) : unitsIn Q x U g ⊆ unitsIn m x U g := by
  intro w hw
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨h₁, h₂.of_dvd_right h⟩

omit [NeZero Q] [NeZero m] in
theorem inverse_cast (ha : IsCoprime a (Q:ℤ)) (h : m ∣ Q) {w : ℕ} (hw : w.Coprime Q) :
    ZMod.castHom h (ZMod m) (inverse a w) = inverse a w := by
  have he := congrArg (ZMod.castHom h (ZMod m)) (inverse_eq ha hw)
  simp only [map_mul, map_intCast, map_natCast, map_one] at he
  have hu := (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr (smaller_coprime ha h).symm
  exact (hu.mul ((ZMod.isUnit_iff_coprime _ _).mpr (hw.of_dvd_right h))).mul_left_cancel
    (he.trans (inverse_eq (smaller_coprime ha h) (hw.of_dvd_right h)).symm)

theorem reduced_dilates (ha : IsCoprime a (Q:ℤ)) (h : m ∣ Q) (b : ZMod m)
    (x U g M : ℕ) :
    dilates a x U g M (expand h b) =
      ∑ w ∈ unitsIn Q x U g, progression (-(b * inverse a w)) M := by
  unfold dilates inverseSum
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  unfold progression
  refine sum_congr rfl fun r _ => ?_
  rw [neg_mul, char_neg, char_neg, mul_assoc, char_expand_mul, map_mul, map_natCast,
    inverse_cast ha h (mem_filter.mp hw).2, mul_comm (r:ZMod m), ← mul_assoc]

def smallLoss (L : ℕ → ℝ) (q : ℕ) := envelope (spacingLoss L) q

theorem smallLoss_subpower (hl : Subpower L) : Subpower (smallLoss L) :=
  (spacingLoss_subpower hl).envelope

theorem dilates_le (hl : Subpower L) (h : BoxBound L)
    (hQ : Q ≤ q) (ha : IsCoprime a (Q:ℤ)) {k : ZMod Q} (hk : k ≠ 0)
    (x U g M : ℕ) :
    ‖dilates a x U g M k‖ ≤ smallLoss L q * (M + 4*(span x U g:ℝ)) := by
  obtain ⟨⟨d,b⟩,he⟩ := unreduced_surjective hk
  let hd := conductor_dvd d
  have hd' := conductor_lt d
  have : Fact (1 < d.val) := ⟨hd'⟩
  change expand hd (b:ZMod d.val) = k at he
  have hz : ∀ w ∈ unitsIn d.val x U g,
      -(b:ZMod d.val)*inverse a w = 0 → span x U g ≤ d.val := by
    intro w hw hw0
    have hu := b.isUnit.neg.mul (inverse_unit (smaller_coprime ha hd) (mem_filter.mp hw).2)
    exact False.elim (hu.ne_zero hw0)
  have he' := spacing_mass hl h hd' (smaller_coprime ha hd) b.isUnit.neg hz M
  simp only [neg_mul, sub_zero] at he'
  rw [← he, reduced_dilates ha]
  refine (norm_sum_le _ _).trans ((sum_le_sum_of_subset_of_nonneg
    (unitsIn_subset hd x U g) (fun i _ _ => norm_nonneg _)).trans (he'.trans ?_))
  have hle : d.val ≤ q := (Nat.le_of_dvd (NeZero.pos _) hd).trans hQ
  exact mul_le_mul_of_nonneg_right (le_envelope (spacingLoss L) hd'.le
    (hle.trans (Nat.le_self_pow (by decide : 2 ≠ 0) q))) (by positivity)

theorem dilates_short (hl : Subpower L) (h : BoxBound L)
    (hQ : Q ≤ q) (ha : IsCoprime a (Q:ℤ)) {k : ZMod Q} (hk : k ≠ 0)
    (hg : 0 < g) (hU : g ≤ U) (hK : K ≤ U) (x : ℕ) :
    ‖dilates a x U g (K/g) k‖ ≤ smallLoss L q * (9*U/g) := by
  have hp := (smallLoss_subpower hl).pos ((NeZero.pos Q).trans_le hQ)
  refine (dilates_le hl h hQ ha hk x U g (K/g)).trans (mul_le_mul_of_nonneg_left ?_ hp.le)
  have hm : ((K/g:ℕ):ℝ) ≤ (U:ℝ)/g :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hK) (by positivity))
  rw [mul_div_assoc]
  have hs := span_le x hg hU
  rw [mul_div_assoc] at hs
  linarith

end BeyondBox.HyperTranslate
