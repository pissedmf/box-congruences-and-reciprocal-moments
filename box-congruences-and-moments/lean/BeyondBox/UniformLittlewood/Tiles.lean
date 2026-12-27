module

public import BeyondBox.UniformLittlewood.Packing

/-!
# C10. Dyadic cells and a uniform bound at a single scale
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.UniformLittlewood

/-- A closed cell in scaled coordinates. The initial origin need not be integral. -/
def tile (n : ℕ) (z : ℝ) : Set ℝ :=
  {x | z ≤ 2^n * x ∧ 2^n * x ≤ z+1}

/-- Origin in the child's rescaled coordinate. -/
def child (L : ℕ) (z : ℝ) (i : ℕ) : ℝ := 2^L * z + i

def marks (n L R : ℕ) (z : ℝ) (P : Set ℝ) : Finset (ℕ × ℕ) :=
  (range (2^L) ×ˢ range (2^R)).filter fun w =>
    ∃ x ∈ tile (n+L+R) (child R (child L z w.1) w.2), x ∈ P

variable {n L R t : ℕ} {z x δ : ℝ} {P : Set ℝ}

theorem sub_tile {i : ℕ} (hi : i < 2^L) :
    tile (n+L) (child L z i) ⊆ tile n z := by
  intro x hx
  have hi' : (i:ℝ)+1 ≤ 2^L := by exact_mod_cast hi
  obtain ⟨hl,hr⟩ := hx
  unfold child at hl hr
  rw [pow_add, mul_comm ((2:ℝ)^n), mul_assoc] at hl hr
  exact ⟨le_of_mul_le_mul_left (by linarith [Nat.cast_nonneg (α:=ℝ) i])
    (by positivity : 0 < (2:ℝ)^L), le_of_mul_le_mul_left (by linarith)
    (by positivity : 0 < (2:ℝ)^L)⟩

def num (R : ℕ) (w : ℕ × ℕ) : ℕ := w.1 * 2^R + w.2

private lemma card_data {w : ℕ × ℕ} (hw : w ∈ marks n L R z P) :
    w.1 < 2^L ∧ w.2 < 2^R := by
  simpa only [mem_product,mem_range] using (mem_filter.mp hw).1

theorem num_lt {w : ℕ × ℕ} (hw : w ∈ marks n L R z P) : num R w < 2^L * 2^R := by
  obtain ⟨hi,hj⟩ := card_data hw
  have hh := Nat.mul_le_mul_right (2^R) hi
  rw [Nat.succ_mul] at hh
  exact (Nat.add_lt_add_left hj _).trans_le hh

theorem num_gap : ∀ i ∈ marks n L R z P, ∀ j ∈ marks n L R z P, i ≠ j →
    1 ≤ |(num R i : ℝ) - num R j| := by
  intro i hi j hj hne
  have hneq : num R i ≠ num R j := by
    intro he
    have ht (w : ℕ × ℕ) (hw : w ∈ marks n L R z P) : num R w % 2^R = w.2 := by
      rw [num, Nat.mul_comm w.1, Nat.mul_add_mod, Nat.mod_eq_of_lt (card_data hw).2]
    have hs : i.2 = j.2 := by rw [← ht i hi, he, ht j hj]
    simp only [num, hs, Nat.add_left_inj] at he
    exact hne (Prod.ext (Nat.eq_of_mul_eq_mul_right (by positivity) he) hs)
  rcases lt_or_gt_of_ne hneq with h|h
  · have h' : (num R i : ℝ)+1 ≤ num R j := by exact_mod_cast h
    linarith [neg_le_abs ((num R i : ℝ)-num R j)]
  · have h' : (num R j : ℝ)+1 ≤ num R i := by exact_mod_cast h
    linarith [le_abs_self ((num R i : ℝ)-num R j)]

theorem tile_approx {w : ℕ × ℕ}
    (hx : x ∈ tile (n+L+R) (child R (child L z w.1) w.2)) :
    |2^t*z + 2^t*(num R w:ℝ)/(2^L*2^R) - 2^(n+t)*x| ≤ 2^t/(2^L*2^R) := by
  obtain ⟨hl,hr⟩ := hx
  simp only [child, pow_add] at hl hr
  simp only [num, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith [mul_le_mul_of_nonneg_left hl
    (show (0:ℝ) ≤ 2^t by positivity), mul_le_mul_of_nonneg_left hr
    (show (0:ℝ) ≤ 2^t by positivity)]

theorem one_scale {C : Set ℝ} (ht : t < L) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hC : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → 1/2 ≤ |c-d|)
    (hP : ∀ x ∈ P, ∃ c ∈ C, |2^(n+t)*x - c| ≤ δ) :
    ((marks n L R z P).card:ℝ) ≤ 80 * (2^t + δ*(2^L * 2^R)) := by
  refine packed_tiles (z := 2^t*z) (fun w => (num R w:ℝ)) (by positivity) (one_le_pow₀ (by norm_num))
    ?_ hδ hδ' ?_ num_gap hC ?_
  · rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · intro w hw
    exact ⟨by positivity,by exact_mod_cast (num_lt hw).le⟩
  intro w hw
  obtain ⟨x,hx,hx'⟩ := (mem_filter.mp hw).2
  obtain ⟨c,hc,hx''⟩ := hP x hx'
  refine ⟨c,hc,(abs_sub_le _ (2^(n+t)*x) _).trans ?_⟩
  rw [add_comm δ]
  exact add_le_add (tile_approx hx) hx''

end BeyondBox.UniformLittlewood
