module

public import BeyondBox.Limit.Step

/-!
# The square cutoff, its positive grid and the corner functions
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins BeyondBox.Pairs.Dilation
open scoped Topology

namespace Limit

variable {α u l A B C X δ t c ε η : ℝ} {r : ℚ} {P Q : ℕ → Prop} {w i j : ℕ}

variable {R : ℝ → ℝ → Prop}

variable {a b x y : ℝ} {f g : ℝ → ℝ → ℝ}

variable {D : ℝ → ℝ → Prop}

def pick (P : ℕ → Prop) (X C : ℝ) (D : ℝ → ℝ → Prop) :=
  ((segmentN ⌊C*X⌋₊) ×ˢ (segmentN ⌊C*X⌋₊)).filter
    fun p => P (p.1*p.2) ∧ D (p.1/X) (p.2/X)

theorem mem_pick :
    (i,j) ∈ pick P X C D ↔ (0 < i ∧ i ≤ ⌊C*X⌋₊) ∧ (0 < j ∧ j ≤ ⌊C*X⌋₊) ∧
       P (i*j) ∧ D (i/X) (j/X) := by
  simp only [pick,mem_filter,mem_product,segmentN,mem_Icc,and_assoc]
  rfl

theorem grid (P : ℕ → Prop) (X C : ℝ) (D : ℝ → ℝ → Prop) :
    integral P X C (mark D) = ((pick P X C D).card:ℝ)/X := by
  rw [pick,← sum_boole,sum_product]
  simp only [integral,mark,ite_and]

theorem fits (hx : 0 < X) (ha : 0 < a) : (i:ℝ)/X ≤ a ↔ i ≤ ⌊a*X⌋₊ := by
  rw [div_le_iff₀ hx,Nat.le_floor_iff (by positivity)]

theorem uncap (h : Jordan D C A) (hx : 0 < X) :
    (i,j) ∈ pick P X C D ↔ 0 < i ∧ 0 < j ∧ P (i*j) ∧ D (i/X) (j/X) := by
  rw [mem_pick]
  constructor
  · exact fun h => ⟨h.1.1,h.2.1.1,h.2.2⟩
  rintro ⟨hi,hj,hp,hd⟩
  have hi' : (0:ℝ) < i/X := by positivity
  obtain ⟨ha,hb⟩ := h.bounded _ _ hi' (by positivity) hd
  have hc := hi'.trans_le ha
  exact ⟨⟨hi,(fits hx hc).mp ha⟩,⟨hj,(fits hx hc).mp hb⟩,hp,hd⟩

theorem at_corner (P : ℕ → Prop) (hx : 0 < X) (ha : 0 < a) (hb : 0 < b)
    (hu : a ≤ C) (hv : b ≤ C) :
    integral P X C (corner a b) = ((rect P X a b).card:ℝ)/X := by
  let D (x y : ℝ) := 0 < x ∧ x ≤ a ∧ 0 < y ∧ y ≤ b
  have he : corner a b = mark D := by
    funext x y
    unfold corner mark D
    split <;> simp_all
  rw [he,grid]
  have hi : pick P X C D = rect P X a b := by
    ext ⟨i,j⟩
    rw [mem_pick,mem_rect]
    unfold D
    rw [fits hx ha,fits hx hb]
    have h₁ : ⌊a*X⌋₊ ≤ ⌊C*X⌋₊ := Nat.floor_mono (by gcongr)
    have h₂ : ⌊b*X⌋₊ ≤ ⌊C*X⌋₊ := Nat.floor_mono (by gcongr)
    have hh : 0 < (i:ℝ)/X ↔ 0 < i := by rw [div_pos_iff_of_pos_right hx,Nat.cast_pos]
    have hj : 0 < (j:ℝ)/X ↔ 0 < j := by rw [div_pos_iff_of_pos_right hx,Nat.cast_pos]
    rw [hh,hj]
    grind
  rw [hi]

end Limit

end BeyondBox.Pairs
