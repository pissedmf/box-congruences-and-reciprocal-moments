module

public import BeyondBox.MarkedComparison.Narrow
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# An explicit small partition preserving any requested relative precision
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

namespace Partition

variable {κ : Type*} {J : κ → Finset ℕ} {i : κ} {a b : ℕ}

def width (M ε : ℝ) := ⌊M * ε⌋₊ + 1

def gridIndex (a D n : ℕ) := (n - (a+1)) / D

theorem grid_cell {D n c : ℕ} (hd : 0 < D) :
    n ∈ Ioc a b ∧ gridIndex a D n = c ↔
      a + c * D < n ∧ n ≤ min b (a + (c+1)*D) := by
  rw [mem_Ioc, gridIndex, le_min_iff]
  constructor
  · rintro ⟨⟨hl,hu⟩,rfl⟩
    have hh := Nat.div_mul_le_self (n-(a+1)) D
    have ht : n - (a+1) < ((n-(a+1))/D + 1) * D :=
      (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    omega
  · rintro ⟨hl,hu,ht⟩
    refine ⟨⟨by omega,hu⟩, le_antisymm ?_ ?_⟩
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.succ_eq_add_one]; omega))
    · exact (Nat.le_div_iff_mul_le hd).mpr (by omega)

def grid (hJ : J i = Ioc a b) (M ε : ℝ) : Intervals J i ℕ where
  cells := fun _ => (J i).image (gridIndex a (width M ε))
  lower := fun _ c => a + c * width M ε
  upper := fun _ c => min b (a + (c+1) * width M ε)
  id := fun _ => gridIndex a (width M ε)
  ordered := by
    intro _ c hc
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hc
    rw [hJ] at hn
    have ht := (grid_cell (Nat.succ_pos ⌊M*ε⌋₊)).mp (And.intro hn rfl)
    exact ht.1.le.trans ht.2
  partition := by
    intro _ n c
    constructor
    · rintro ⟨hn,rfl⟩
      exact ⟨mem_image_of_mem _ hn,(grid_cell (Nat.succ_pos _)).mp ⟨hJ ▸ hn,rfl⟩⟩
    · rintro ⟨_,hc⟩
      rw [hJ]
      exact (grid_cell (Nat.succ_pos _)).mpr hc

theorem grid_narrow (hJ : J i = Ioc a b) {M ε : ℝ} (hp : 0 ≤ M) (he : 0 ≤ ε)
    (ha : M ≤ (a:ℝ)+1) (y : κ → ℕ) (c : ℕ) :
    ((grid hJ M ε).upper y c : ℝ) ≤ (1+ε)*(((grid hJ M ε).lower y c:ℝ)+1) := by
  refine narrow_width (M := M) he ?_ ?_
  · change M ≤ (↑(a + c * width M ε):ℝ) + 1
    exact ha.trans (add_le_add (Nat.cast_le.mpr (Nat.le_add_right _ _)) le_rfl)
  · have h := Nat.floor_le (mul_nonneg hp he)
    have hu : min b (a + (c+1) * width M ε) ≤ a + (c+1) * width M ε := min_le_right _ _
    have hv : (↑(min b (a + (c+1) * width M ε)):ℝ) ≤ ↑(a + (c+1) * width M ε) :=
      Nat.cast_le.mpr hu
    simp only [grid,width] at hv ⊢
    push_cast at hv ⊢
    linarith

theorem grid_card (hJ : J i = Ioc a b) {M ε : ℝ} (hp : 0 < M) (he : 0 < ε)
    (hb : (b:ℝ) ≤ 2*M) (y : κ → ℕ) :
    (((grid hJ M ε).cells y).card:ℝ) ≤ 2/ε + 1 := by
  have hs : (grid hJ M ε).cells y ⊆ range (⌊2/ε⌋₊ + 1) := by
    intro c hc
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hc
    let k := gridIndex a (width M ε) n
    rw [hJ] at hn
    have hu : k * width M ε ≤ b := (Nat.div_mul_le_self _ _).trans
      ((Nat.sub_le n (a+1)).trans (mem_Ioc.mp hn).2)
    have hv : (k:ℝ) * ↑(width M ε) ≤ 2*M := by
      rw [← Nat.cast_mul]
      exact (Nat.cast_le.mpr hu).trans hb
    have hw : M * ε ≤ (width M ε:ℝ) := by
      unfold width
      push_cast
      exact (Nat.lt_floor_add_one _).le
    rw [mem_range,Nat.lt_succ_iff]
    apply Nat.le_floor
    rw [le_div_iff₀ he]
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc,mul_comm ε M]
    exact (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg k)).trans hv
  have h := card_le_card hs
  rw [card_range] at h
  refine (Nat.cast_le.mpr h).trans ?_
  push_cast
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl

end Partition

end BeyondBox.MarkedComparison
