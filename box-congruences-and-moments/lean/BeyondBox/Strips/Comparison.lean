module

public import BeyondBox.Strips.Indicators

/-!
# Upper and lower comparisons using the product cutoff
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

open BeyondBox.Pairs.Dilation (sample tile)
open scoped Topology

variable {c u F Z Y q : ℝ} {S T E M : Finset ℕ} {w m d : ℕ}
  {L : Finset (ℕ × ℕ)}

open PrimeSum Buckets
open scoped ContDiff

open BeyondBox.Pairs.Dilation (coord)
open BeyondBox.Pairs.Fourier

variable {a x y z η : ℝ} {f g : ℝ → ℝ} {l : Partition ε J n}

namespace Partition

variable (l)

theorem lower (hx : 0 < X) (he : 0 < η) (hM : M = sample r u c X (exp (A+B)))
    (h : Counts (Size.box M ⌊exp A*X⌋₊ ⌊exp B*X⌋₊) (fun x => ¬l.kept x.1 x.2) Z) :
    ((tile r u c X (exp A) (exp B)).card:ℝ) ≤ l.smooth M η X A B + Z := by
  rw [Dilation.tile_eq hx,← hM,← card_filter_add_card_filter_not
    (fun x => l.kept x.1 x.2),Nat.cast_add,← count]
  refine add_le_add ?_ (h _ (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2))
  subst M
  unfold smooth total
  apply sum_le_sum
  intro w hw
  refine sum_le_sum fun i hi => ?_
  split
  · have hp := Nat.pos_of_mem_divisors hi
    have hq := Nat.div_pos (Nat.divisor_le hi) hp
    refine above he hx hp hq ?_
    have ht := Dilation.before hx hw
    have he' : log (w:ℝ) = log i + log (w/i:ℕ) := by
      calc
        _ = log ((i*(w/i):ℕ):ℝ) := by rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hi).1]
        _ = _ := by rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    unfold coord
    unfold Dilation.left at ht
    linarith
  exact le_rfl

theorem upper (hx : 0 < X) (he : 0 < η)
    (hm : ∀ w ∈ M, inside r u (c/X) w) :
    l.smooth M η X A B ≤ ((tile r u c X (exp (A+η)) (exp (B+η))).card:ℝ) := by
  refine le_trans (b:=l.total M (sharp (A+η) (B+η) X)) ?_ ?_
  · unfold smooth total
    refine sum_le_sum fun w _ => sum_le_sum fun i hi => ?_
    split
    · have hp := Nat.pos_of_mem_divisors hi
      have hq := Nat.div_pos (Nat.divisor_le hi) hp
      exact below he hx hp hq
    exact le_rfl
  rw [count,Nat.cast_le]
  apply card_le_card
  rintro ⟨i,j⟩ h
  obtain ⟨hi,hj,hw⟩ := mem_box.mp (mem_filter.mp h).1
  exact Dilation.mem_tile.mpr ⟨hi,hj,hm _ hw⟩

theorem transfer (hx : 0 < X) (he : 0 < η) (hM : M = sample r u c X (exp (A+B)))
    (h : Counts (Size.box M ⌊exp A*X⌋₊ ⌊exp B*X⌋₊) (fun x => ¬l.kept x.1 x.2) Z)
    (hc : |l.smooth M η X A B - l.smooth M η X x y| ≤ Y) :
    ((tile r u c X (exp A) (exp B)).card:ℝ) ≤
      (tile r u c X (exp (x+η)) (exp (y+η))).card + (Y+Z) := by
  have ht := l.lower hx he hM h
  have he' : ∀ w ∈ M, inside r u (c/X) w := by
    rw [hM]; exact fun _ hw => (mem_filter.mp hw).2
  linarith only [ht,(abs_le.mp hc).2,l.upper (A:=x) (B:=y) hx he he']
end Partition

end Thin

end BeyondBox.Pairs
