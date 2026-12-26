module

public import BeyondBox.Strips.Step

/-!
# Exact indicators for both coordinates of an anchored rectangle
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

def sharp (A B X : ℝ) (i j : ℕ) : ℝ :=
  if i ≤ ⌊exp A*X⌋₊ ∧ j ≤ ⌊exp B*X⌋₊ then 1 else 0

theorem count (l : Partition ε J n) (M : Finset ℕ) (A B X : ℝ) :
    l.total M (sharp A B X) =
      ((Size.box M ⌊exp A*X⌋₊ ⌊exp B*X⌋₊).filter (fun x => l.kept x.1 x.2)).card := by
  let f (i j : ℕ) := ((if l.kept i j then sharp A B X i j else 0:ℝ):ℂ)
  have hs : scopedTo f ⌊exp A*X⌋₊ ⌊exp B*X⌋₊ := by
    intro i j _ _ h
    by_contra hn
    simp [f,sharp,hn] at h
  apply Complex.ofReal_injective
  simp only [total,Complex.ofReal_sum]
  change Size.evaluate M f = _
  rw [Size.regroup M hs,← sum_boole,Complex.ofReal_sum]
  refine sum_congr rfl ?_
  rintro ⟨i,j⟩ h
  obtain ⟨hi,hj,_⟩ := mem_box.mp h
  simp only [f,sharp,hi.2,hj.2,and_self,ite_true]

def edge (η X A B : ℝ) (i j : ℕ) :=
  wall η (-log X-A+log i) + wall η (-log X-B+log j) - 1

theorem above (he : 0 < η) (hx : 0 < X) (hi : 0 < i) (hj : 0 < j)
    (hs : coord X i + coord X j ≤ A+B) :
    sharp A B X i j ≤ edge η X A B i j := by
  have h (x : ℝ) : 0 ≤ wall η x := smoothTransition.nonneg _
  have ha : coord X i ≤ A → wall η (-log X-A+log i) = 1 :=
    fun ht => wall_left he (by unfold coord at ht; linarith)
  have hb : coord X j ≤ B → wall η (-log X-B+log j) = 1 :=
    fun ht => wall_left he (by unfold coord at ht; linarith)
  simp only [edge,sharp,← Dilation.coord_le hx hi,← Dilation.coord_le hx hj]
  split
  · rename_i ht
    rw [ha ht.1,hb ht.2]; norm_num
  rcases le_total (coord X i) A with ht|ht
  · rw [ha ht]; linarith [h (-log X-B+log j)]
  rw [hb (by linarith)]; linarith [h (-log X-A+log i)]

theorem below (he : 0 < η) (hx : 0 < X) (hi : 0 < i) (hj : 0 < j) :
    edge η X A B i j ≤ sharp (A+η) (B+η) X i j := by
  have h (x : ℝ) : wall η x ≤ 1 := smoothTransition.le_one _
  simp only [edge,sharp,← Dilation.coord_le hx hi,← Dilation.coord_le hx hj]
  split
  · linarith [h (-log X-A+log i),h (-log X-B+log j)]
  rename_i hn
  by_cases ht : coord X i ≤ A+η
  · have hy : B+η < coord X j := lt_of_not_ge (fun h => hn ⟨ht,h⟩)
    unfold coord at hy
    rw [wall_right he (show η ≤ -log X-B+log j by linarith)]
    linarith [h (-log X-A+log i)]
  unfold coord at ht
  rw [wall_right he (show η ≤ -log X-A+log i by linarith)]
  linarith [h (-log X-B+log j)]
end Partition

end Thin

end BeyondBox.Pairs
