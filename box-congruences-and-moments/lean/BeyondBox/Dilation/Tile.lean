module

public import BeyondBox.Dilation.Fiber

/-!
# Positive integer points of an anchored rectangle
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Divisor BeyondBox.Pairs.Fourier
open scoped ContDiff Topology

namespace Dilation

variable {A B C D X δ t l q k K c u ε : ℝ} {r : ℚ} {Y i n : ℕ} {S : Finset ℕ}

variable {F : ℝ → ℝ} {L h s z : ℝ} {T : Finset (ℝ → ℝ)} {w : ℕ}

def tile (α u c X a b : ℝ) :=
  ((segmentN ⌊a*X⌋₊) ×ˢ (segmentN ⌊b*X⌋₊)).filter
    (fun p => inside α u (c/X) (p.1*p.2))

def mass (r : ℚ) (u c X A B : ℝ) :=
  ((tile r u c X (exp A) (exp B)).card:ℝ)/X

variable {α b : ℝ} {j : ℕ}

theorem mem_tile :
    (i,j) ∈ tile α u c X A B ↔
    (0 < i ∧ i ≤ ⌊A*X⌋₊) ∧ (0 < j ∧ j ≤ ⌊B*X⌋₊) ∧ inside α u (c/X) (i*j) := by
  simp only [tile,mem_filter,mem_product,segmentN,mem_Icc,and_assoc]
  rfl

theorem tile_eq (hx : 0 < X) (r : ℚ) (u c A B : ℝ) :
    tile r u c X (exp A) (exp B) =
      Size.box (sample r u c X (exp (A+B))) ⌊exp A*X⌋₊ ⌊exp B*X⌋₊ := by
  ext ⟨i,j⟩
  rw [mem_tile,mem_box]
  constructor
  · rintro ⟨hi,hj,hv⟩
    have hh : exp A*X*(exp B*X) ≤ exp (A+B)*X^2 := le_of_eq (by rw [exp_add]; ring)
    have hm := product_cut hh ((Nat.le_floor_iff (by positivity)).mp hi.2)
      ((Nat.le_floor_iff (by positivity)).mp hj.2)
    exact ⟨hi,hj,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hi.1 hj.1,hm⟩,hv⟩⟩
  exact fun h => ⟨h.1,h.2.1,(mem_filter.mp h.2.2).2⟩

theorem coord_le (hx : 0 < X) (hi : 0 < i) :
    coord X i ≤ A ↔ i ≤ ⌊exp A*X⌋₊ := by
  have hp : (0:ℝ) < i := by exact_mod_cast hi
  rw [Nat.le_floor_iff (by positivity),← log_le_log_iff hp (by positivity),
    log_mul (by positivity) hx.ne',log_exp,coord]
  constructor <;> intro <;> linarith

theorem both (hx : 0 < X) (hi : 0 < i) (hj : 0 < j) :
    left (i*j) X B ≤ coord X i ∧ coord X i ≤ A ↔ i ≤ ⌊exp A*X⌋₊ ∧ j ≤ ⌊exp B*X⌋₊ := by
  rw [← coord_le hx hi,← coord_le hx hj,left,coord,coord,Nat.cast_mul,
    log_mul (by positivity) (by positivity)]
  constructor <;> intro h <;> constructor <;> linarith

end Dilation

end BeyondBox.Pairs
