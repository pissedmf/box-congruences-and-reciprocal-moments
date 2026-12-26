module

public import BeyondBox.Targets.Short

/-!
# Exact counting of lifts before projecting the interval onto the circle
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Thin
open scoped Topology

namespace Targets

variable {a z : ℤ} {q h i j k d m n u v : ℕ} {x y A B C X ε ρ η θ δ H : ℝ} {r : ℚ}

variable {α b l : ℝ} {w : ℕ}

private theorem one_piece (hl : l ≤ 1) (α b : ℝ) (w : ℕ) :
    (if inside α b l w then (1:ℝ) else 0) =
      ((integers (b-α*w) (b+l-α*w)).card:ℝ) := by
  have he (t : ℤ) : t ∈ integers (b-α*w) (b+l-α*w) ↔
      α*w-(-t:ℤ) ∈ Set.Ico b (b+l) := by
    rw [mem_integers,Set.mem_Ico,Set.mem_Ico,Int.cast_neg]
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
  split
  · rename_i h
    obtain ⟨z,hz⟩ := h
    suffices integers (b-α*w) (b+l-α*w) = {-z} by simp [this]
    ext t
    rw [mem_singleton,he]
    constructor
    · intro ht
      have := Arc.unique hl ht hz
      omega
    rintro rfl
    rwa [neg_neg]
  rename_i h
  have hs : integers (b-α*w) (b+l-α*w) = ∅ :=
    eq_empty_of_forall_notMem (fun t ht => h ⟨_,(he t).mp ht⟩)
  simp [hs]

private theorem endpoints (hxy : x ≤ y) :
    ((integers x y).card:ℝ) = (⌈y⌉:ℝ) - (⌈x⌉:ℝ) := by
  rw [integers,Int.card_Ico,← Int.cast_natCast,
    Int.toNat_of_nonneg (sub_nonneg.mpr (Int.ceil_mono hxy)),Int.cast_sub]

theorem pieces (hp : 0 ≤ l) (hl : l ≤ 1) (α b : ℝ) (w d : ℕ) :
    ∑ j ∈ range d, (if inside α (b+j*l) l w then (1:ℝ) else 0) =
      ((integers (b-α*w) (b+d*l-α*w)).card:ℝ) := by
  let f := fun j : ℕ => (⌈b+j*l-α*w⌉:ℝ)
  refine Eq.trans (b := ∑ j ∈ range d, (f (j+1)-f j)) ?_ ?_
  · apply sum_congr rfl
    intro j _
    rw [one_piece hl,endpoints (by linarith)]
    unfold f
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
  rw [sum_range_sub,endpoints (by linarith [mul_nonneg (Nat.cast_nonneg d) hp])]
  simp [f]

def startAt (r : ℚ) (z : ℤ) := ((z:ℝ)+1)/r.den

theorem lifts (r : ℚ) (z : ℤ) (w k : ℕ) :
    (integers (startAt r z-r*w) (startAt r z+(k:ℝ)/r.den-r*w)).card =
      ((segmentN k).filter fun t : ℕ => r.num*w ≡ z+t [ZMOD (r.den:ℤ)]).card := by
  let f := fun y : ℤ => r.num*w+r.den*y-z
  have hp : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have he (y : ℤ) : y ∈ integers (startAt r z-r*w) (startAt r z+(k:ℝ)/r.den-r*w) ↔
      1 ≤ f y ∧ f y < (k:ℤ)+1 := by
    have hg : (1 ≤ f y ∧ f y < (k:ℤ)+1) ↔
        (1 ≤ (f y:ℝ) ∧ (f y:ℝ) < k+1) := by norm_cast
    rw [hg,mem_integers,Set.mem_Ico,startAt,Rat.cast_def]
    unfold f
    push_cast
    constructor <;> rintro ⟨h₁,h₂⟩ <;> field_simp at h₁ h₂ ⊢ <;> constructor <;> linarith
  refine card_bij (fun y _ => (f y).toNat) ?_ ?_ ?_
  · intro y hy
    have := (he y).mp hy
    refine mem_filter.mpr ⟨mem_Icc.mpr (by omega),Int.modEq_iff_dvd.mpr ⟨y,?_⟩⟩
    rw [Int.toNat_of_nonneg (by omega)]
    unfold f
    ring
  · intro y hy y' hy' ht
    have h₁ := (he y).mp hy
    have h₂ := (he y').mp hy'
    have heq : f y = f y' := by omega
    unfold f at heq
    exact mul_left_cancel₀ (by exact_mod_cast r.den_pos.ne' : (r.den:ℤ) ≠ 0)
      (by linarith : (r.den:ℤ)*y = r.den*y')
  · intro t ht
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ht
    have := mem_Icc.mp h₁
    obtain ⟨y,hy⟩ := Int.modEq_iff_dvd.mp h₂
    have hf : f y = t := by unfold f; linarith
    exact ⟨y,(he y).mpr (by omega),by omega⟩

end Targets

end BeyondBox.Pairs
