module

public import BeyondBox.Dilation.Tile

/-!
# Exact mass as a sum of divisor interval counts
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

theorem fiber (hx : 0 < X) {W : Finset ℕ} (hw : w ∈ W) (A B : ℝ) :
    (((Size.box W ⌊exp A*X⌋₊ ⌊exp B*X⌋₊).filter (fun p => p.1*p.2=w)).card:ℝ) =
      freq A B X w := by
  rw [freq]
  unfold flag
  rw [sum_boole,Nat.cast_inj]
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨i,j⟩ hp
    obtain ⟨hm,rfl⟩ := mem_filter.mp hp
    obtain ⟨hi,hj,_⟩ := mem_box.mp hm
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,
      (Nat.mul_pos hi.1 hj.1).ne'⟩,(both hx hi.1 hj.1).mpr ⟨hi.2,hj.2⟩⟩
  · rintro ⟨i,j⟩ hp ⟨i',j'⟩ hp' he
    change i = i' at he
    subst i'
    obtain ⟨hp,hh⟩ := mem_filter.mp hp
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (mem_box.mp hp).1.1
      (hh.trans (mem_filter.mp hp').2.symm))
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  have hp := Nat.pos_of_mem_divisors hi
  have hj := Nat.div_pos (Nat.divisor_le hi) hp
  have hh := Nat.mul_div_cancel' (Nat.mem_divisors.mp hi).1
  have hu := (both (A:=A) (B:=B) hx hp hj).mp (by rwa [hh])
  exact ⟨(i,w/i),mem_filter.mpr
    ⟨mem_box.mpr ⟨⟨hp,hu.1⟩,⟨hj,hu.2⟩,hh.symm ▸ hw⟩,hh⟩,rfl⟩

theorem by_fiber (hx : 0 < X) (W : Finset ℕ) (A B : ℝ) :
    ((Size.box W ⌊exp A*X⌋₊ ⌊exp B*X⌋₊).card:ℝ) =
      ∑ w ∈ W, freq A B X w := by
  have hm (p) (hp : p ∈ Size.box W ⌊exp A*X⌋₊ ⌊exp B*X⌋₊) : p.1*p.2 ∈ W :=
    (mem_region.mp hp).2.2
  have he := sum_fiberwise_of_maps_to hm (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [← he]
  exact sum_congr rfl fun _ hw => fiber hx hw A B

theorem by_product (hx : 0 < X) (r : ℚ) (u c A B : ℝ) :
    ((tile r u c X (exp A) (exp B)).card:ℝ) =
      ∑ w ∈ sample r u c X (exp (A+B)), freq A B X w := by
  rw [tile_eq hx,by_fiber hx]

theorem lower (hx : 0 < X) (r : ℚ) (u c A B : ℝ) (D : ℝ) :
    ∑ w ∈ sample r u c X D, freq A B X w ≤
    ((tile r u c X (exp A) (exp B)).card:ℝ) := by
  rw [← by_fiber hx,Nat.cast_le]
  apply card_le_card
  rintro ⟨i,j⟩ hp
  obtain ⟨hi,hj,hw⟩ := mem_box.mp hp
  exact mem_tile.mpr ⟨hi,hj,(mem_filter.mp hw).2⟩

end Dilation

end BeyondBox.Pairs
