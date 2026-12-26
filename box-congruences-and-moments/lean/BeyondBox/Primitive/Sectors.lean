module

public import BeyondBox.Arc.Window

/-!
# Counting primitive directions in two ranges of slopes
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Size

namespace Primitive

variable {ι : Type*} {s : Finset ι} {B D : ℝ} {a b : ι → ℝ}

theorem separated (f : ι → ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, |f i| ≤ B)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |f i - f j|) :
    (s.card:ℝ) ≤ 2*B+3 := by
  have hi : Set.InjOn (fun i => ⌊f i⌋) ↑s := by
    intro i h₁ j h₂ he
    change ⌊f i⌋ = ⌊f j⌋ at he
    by_contra hn
    have he' := congrArg (Int.cast : ℤ → ℝ) he
    have hh : |f i - f j| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [Int.floor_le (f i),Int.floor_le (f j),
        Int.lt_floor_add_one (f i),Int.lt_floor_add_one (f j)]
    exact (hs i h₁ j h₂ hn).not_gt hh
  have hm : s.image (fun i => ⌊f i⌋) ⊆ Arc.integers (-B-1) (B+1) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [Arc.mem_integers,Set.mem_Ico]
    constructor <;> linarith [abs_le.mp (h i hi),Int.floor_le (f i),Int.lt_floor_add_one (f i)]
  rw [← card_image_of_injOn hi]
  exact (Nat.cast_le.mpr (card_le_card hm)).trans
    ((Arc.upper_count (by linarith)).trans_eq (by ring))

theorem sector (hb : 0 < B) (hd : 0 < D)
    (hu : ∀ i ∈ s, a i ≠ 0 ∧ |a i| ≤ B ∧ |b i| * B ≤ D * |a i|)
    (hv : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |b i * a j - b j * a i|) :
    (s.card:ℝ) ≤ 2*(B*D)+3 := by
  let f (i) := B^2 * b i / a i
  apply separated f (by positivity)
  · intro i hi
    obtain ⟨ha,_,h⟩ := hu i hi
    rw [show f i = B^2*b i/a i from rfl,abs_div,abs_mul,abs_of_pos (sq_pos_of_pos hb),
      div_le_iff₀ (abs_pos.mpr ha)]
    linarith [mul_le_mul_of_nonneg_left h hb.le]
  intro i hi j hj hn
  obtain ⟨ha,hi',_⟩ := hu i hi
  obtain ⟨hc,hj',_⟩ := hu j hj
  have he : f i - f j = B^2*(b i*a j-b j*a i)/(a i*a j) := by
    unfold f
    field_simp
  rw [he,abs_div,abs_mul,abs_of_pos (sq_pos_of_pos hb),one_le_div
    (abs_pos.mpr (mul_ne_zero ha hc)),abs_mul]
  rw [sq]
  exact (mul_le_mul hi' hj' (abs_nonneg _) hb.le).trans
    (le_mul_of_one_le_right (by positivity) (hv _ hi _ hj hn))

end Primitive

end BeyondBox.Pairs
