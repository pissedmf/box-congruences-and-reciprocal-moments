module

public import BeyondBox.Arc.Grid

/-!
# Half-open arcs and the perturbation of one reduced grid
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Size

namespace Arc

variable {r : ℚ} {d i j : ℕ} {a z t : ℤ}

variable {α u l : ℝ}

def inside (α u l : ℝ) (i : ℕ) := ∃ z : ℤ, α*i-z ∈ Set.Ico u (u+l)

def hits (α u l : ℝ) (X : ℕ) := (segmentN X).filter (inside α u l)

def count (α u l : ℝ) (X : ℕ) : ℝ := (hits α u l X).card

def integers (x y : ℝ) := Ico ⌈x⌉ ⌈y⌉

theorem mem_integers {x y : ℝ} : z ∈ integers x y ↔ (z:ℝ) ∈ Set.Ico x y := by
  rw [integers,mem_Ico,Int.ceil_le,Int.lt_ceil,Set.mem_Ico]

theorem upper_count {x y : ℝ} (h : x ≤ y) : ((integers x y).card:ℝ) ≤ y-x+1 := by
  rw [integers,Int.card_Ico,← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (Int.ceil_mono h)),
    Int.cast_sub]
  linarith [Int.ceil_lt_add_one y,Int.le_ceil x]

theorem lower_count (x y : ℝ) : y-x-1 ≤ ((integers x y).card:ℝ) := by
  rw [integers,Int.card_Ico]
  have h : ((⌈y⌉ - ⌈x⌉ : ℤ):ℝ) ≤ ((⌈y⌉ - ⌈x⌉ : ℤ).toNat:ℝ) := by
    exact_mod_cast Int.self_le_toNat _
  rw [Int.cast_sub] at h
  linarith [Int.ceil_lt_add_one x,Int.le_ceil y]

theorem unique (hl : l ≤ 1) (hz : α*i-z ∈ Set.Ico u (u+l))
    (ht : α*i-t ∈ Set.Ico u (u+l)) : z = t := by
  have h₁ : (z:ℝ) < t + 1 := by linarith [hz.1,ht.2]
  have h₂ : (t:ℝ) < z + 1 := by linarith [ht.1,hz.2]
  have h₃ : z < t + 1 := by exact_mod_cast h₁
  have h₄ : t < z + 1 := by exact_mod_cast h₂
  omega

def close (α : ℝ) (r : ℚ) := |α*r.den-r.num| ≤ (r.den:ℝ)⁻¹

theorem drift (h : close α r) (hi : i ∈ segmentN r.den) (z : ℤ) :
    |(r.den:ℝ)*(α*i-z) - grid r i z| ≤ 1 := by
  have hd : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have he : (r.den:ℝ)*(α*i-z) - grid r i z = (α*r.den-r.num)*i := by
    unfold grid
    push_cast
    ring
  rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i)]
  exact (mul_le_mul h (Nat.cast_le.mpr (mem_Icc.mp hi).2) (by positivity)
    (by positivity)).trans_eq (inv_mul_cancel₀ hd.ne')

end Arc

end BeyondBox.Pairs
