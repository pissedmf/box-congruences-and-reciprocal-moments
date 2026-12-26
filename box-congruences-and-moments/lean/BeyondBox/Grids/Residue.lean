module

public import BeyondBox.Correlation.Unbounded
public import BeyondBox.Hyperbola.Full

/-!
# A residue count with no rounding term, including nonunit multipliers
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc
open scoped Topology ContDiff ENNReal

namespace Correlation

variable {k d p q n m i j u v w L N : ℕ} {α x y z R A B C D t ε : ℝ} {a : ℤ}

open Hyperbola (congr complete_row)
namespace Grids

variable {b M P r : ℕ} {U V X Y Z Δ : ℝ}

def small (q b : ℕ) (Z : ℝ) := (segmentN q).filter fun A : ℕ =>
  ∃ l : ℤ, l ≠ 0 ∧ |(l:ℝ)| ≤ Z ∧ (q:ℤ) ∣ (b:ℤ)*A-l

private def row (q b : ℕ) (h : ℤ) :=
  (segmentN q).filter (fun A => Hyperbola.congr 1 h q (b,A))

private theorem size_row (hq : 0 < q) (b : ℕ) (h : ℤ) :
    (row q b h).card ≤ q.gcd b := by
  rw [row,complete_row hq (isCoprime_one_left)]
  split <;> simp

theorem size_small (hq : 0 < q) (b : ℕ) (hZ : 0 ≤ Z) :
    ((small q b Z).card:ℝ) ≤ 2*Z := by
  let g := q.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b hq
  let s := segmentN ⌊Z/g⌋₊
  let t := fun i : ℕ => row q b ((g:ℤ)*i) ∪ row q b (-((g:ℤ)*i))
  have ht : small q b Z ⊆ s.biUnion t := by
    intro A hA
    obtain ⟨ha,l,hl,hu,hv⟩ := mem_filter.mp hA
    have hd : (g:ℤ) ∣ l := Hyperbola.required (a:=1) (q:=q) (u:=b) (v:=A)
      (h:=l) (by simpa only [Hyperbola.congr,one_mul] using hv)
    obtain ⟨i,rfl⟩ := hd
    have hi : i ≠ 0 := by intro he; simp [he] at hl
    have he : (i.natAbs:ℝ) ≤ Z/g := by
      rw [le_div_iff₀' (by positivity),← Int.cast_natCast i.natAbs,Int.natCast_natAbs,Int.cast_abs]
      simpa only [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) g)] using hu
    refine mem_biUnion.mpr ⟨i.natAbs,mem_Icc.mpr ⟨by omega,Nat.le_floor he⟩,?_⟩
    rcases le_total 0 i with h|h
    · apply mem_union_left
      exact mem_filter.mpr ⟨ha,by simpa only [Hyperbola.congr,one_mul,Int.natAbs_of_nonneg h]⟩
    apply mem_union_right
    refine mem_filter.mpr ⟨ha,?_⟩
    have hf : (i.natAbs:ℤ) = -i := by omega
    simpa only [Hyperbola.congr,one_mul,hf,mul_neg,neg_neg]
  have hc := (card_le_card ht).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ (2*g)
    (fun i _ => (card_union_le _ _).trans (by
      rw [two_mul]
      exact Nat.add_le_add (size_row hq _ _) (size_row hq _ _)))))
  rw [show s.card = ⌊Z/g⌋₊ from segment_card _,smul_eq_mul] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  push_cast
  have hx := (le_div_iff₀ (by positivity : (0:ℝ) < g)).mp
    (Nat.floor_le (div_nonneg hZ (Nat.cast_nonneg g)))
  linarith

end Grids

end Correlation

end BeyondBox.Pairs
