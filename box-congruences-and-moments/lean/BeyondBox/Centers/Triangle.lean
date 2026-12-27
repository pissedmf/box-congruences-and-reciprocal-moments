module

public import BeyondBox.Centers.Geometric

/-!
# Splitting a triangular block by its index difference
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Centers

variable {α θ μ A B C L U V X Y W p s u y x t β δ ε κ K a b : ℝ}
variable {d h i j k m n q w N M R D T E : ℕ}

def diagonalStrip (k n : ℕ) := ((Ioc k (k+n)) ×ˢ (Ioc k (k+n))).filter
  fun z => z.1 < z.2

def delta (α : ℝ) (z : ℕ × ℕ) := α*((z.2:ℝ)^2-(z.1:ℝ)^2)

def sumAt {ι : Type*} (s : Finset ι) (ξ : ι → ℝ) (h : ℕ) :=
  ∑ i ∈ s, e (h*ξ i)

def triangle (α : ℝ) (k n h : ℕ) := sumAt (diagonalStrip k n) (delta α) h

theorem strip_iff {v : ℕ × ℕ} :
    v ∈ diagonalStrip k n ↔ k < v.1 ∧ v.1 < v.2 ∧ v.2 ≤ k+n := by
  simp only [diagonalStrip,mem_filter,mem_product,mem_Ioc]
  omega

theorem diagonal_zero (n : ℕ) : diagonalStrip 0 n = index n := by
  ext z
  rw [strip_iff,zero_add,Spectrum.index_mem]

def origin (α : ℝ) (k u h : ℕ) := h*α*((u:ℝ)^2+2*u*(k+1))

theorem fixed_gap (α : ℝ) (k n h : ℕ) :
    triangle α k n h = ∑ u ∈ segmentN n,
      ∑ i ∈ range (n-u), e (origin α k u h + 2*α*h*u*i) := by
  let W := (segmentN n).sigma (fun u => range (n-u))
  have hw : ∀ z ∈ W, z.1 ∈ segmentN n ∧ z.2 < n-z.1 := by
    intro z hz
    simpa [W] using hz
  symm
  rw [sum_sigma']
  unfold triangle sumAt
  refine sum_bij (fun z _ => (k+1+z.2,k+1+z.2+z.1)) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hu,hi⟩ := hw z hz
    rw [seg] at hu
    rw [strip_iff]
    dsimp
    omega
  · rintro ⟨u,i⟩ _ ⟨v,j⟩ _ he
    simp only [Prod.mk.injEq,Sigma.mk.injEq,heq_eq_eq] at he ⊢
    omega
  · rintro ⟨i,j⟩ hz
    simp only [strip_iff] at hz
    refine ⟨⟨j-i,i-k-1⟩,?_,?_⟩
    · simp only [mem_sigma,seg,mem_range]
      omega
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨u,i⟩ _
    simp only [delta,origin]
    congr 1
    push_cast
    ring

theorem triangle_le (α : ℝ) (k n h : ℕ) :
    ‖triangle α k n h‖ ≤ ∑ u ∈ segmentN n, kernel n (2*α*h*u) := by
  rw [fixed_gap]
  exact (norm_sum_le _ _).trans (sum_le_sum fun u _ =>
    translated _ _ (Nat.sub_le _ _))

theorem triangle_major (α : ℝ) (k n h : ℕ) : ‖triangle α k n h‖ ≤ major (2*α) n h :=
  (triangle_le ..).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

end Centers

end BeyondBox.Pairs
