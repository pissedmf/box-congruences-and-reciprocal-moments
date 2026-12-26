module

public import BeyondBox.Size.Lift

/-!
# A finite list of allowable directions for each invariant weight
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Size

variable {k K L : Type*} [Field k] [Field K] [Field L] {r W : ℕ}

open BoxMoments BoxMoments.Scaling

variable (D : Scale L) (A : Subfield L)

abbrev Choices (r W : ℕ) := Option (Fin r × Fin (W+1))

def candidates {R : Type*} [CommRing R] (v : Fin (r+1) → R) : Choices r W → R
  | none => v (Fin.last r)
  | some (i,j) => (j.val:R) * v i.succ + v i.castSucc

theorem compatible {R T : Type*} [CommRing R] [CommRing T] (φ : R →+* T)
    (v : Fin (r+1) → R) (j : Choices r W) :
    φ (candidates v j) = candidates (φ ∘ v) j := by
  rcases j with _|⟨i,j⟩ <;> simp [candidates]

def Large (k : Type*) [Field k] (W : ℕ) :=
  ∀ n : ℕ, 0 < n → n ≤ 2^W → (n:k) ≠ 0

theorem Large.injective (h : Large k W) :
    Function.Injective (fun i : Fin (W+1) => (i.val:k)) := by
  have ne (i j : Fin (W+1)) (hi : i < j) : (i.val:k) ≠ j.val := by
    intro hz
    have hj : j.val ≤ W := Nat.le_of_lt_succ j.isLt
    have hh := h (j.val-i.val) (Nat.sub_pos_of_lt hi)
      ((Nat.sub_le _ _).trans (hj.trans Nat.lt_two_pow_self.le))
    rw [Nat.cast_sub hi.le,← hz,sub_self] at hh
    exact hh rfl
  intro i j hij
  exact le_antisymm (not_lt.mp fun ht => ne j i ht hij.symm)
    (not_lt.mp fun ht => ne i j ht hij)

variable [Algebra k K]

theorem products_mem (S : Submodule k K) (v : Fin (r+1) → K) (hk : Large k W)
    (h : ∀ j : Choices r W, (candidates v j)^W ∈ S) :
    ∀ i : Index r W, products v i ∈ S := by
  rintro (_|⟨i,j⟩)
  · exact h none
  have hj := j.isLt.le
  exact mixed S _ _ _ hk.injective (fun t => by
    rw [Algebra.smul_def,map_natCast]
    exact h (some (i,t))) _ hj (hk _ (Nat.choose_pos hj) (Nat.choose_le_two_pow _ _))

structure Rows (r : ℕ) where
  T : D.Res
  free : Transcendental (ground D A) T
  p : Fin (r+1) → Polynomial (ground D A)
  nz : ∀ i, p i ≠ 0
  strict : StrictMono (fun i => (p i).natDegree)
  v : Fin (r+1) → D.ring
  reduce : ∀ i, D.red (v i) = aeval T (p i)

variable {D A}

theorem Rows.lower (R : Rows D A r) (S : Submodule A L) [Module.Finite A S]
    (hk : Large (ground D A) W)
    (h : ∀ j : Choices r W, D.red ((candidates R.v j)^W) ∈ reduction D A S) :
    r*W+1 ≤ Module.finrank A S := by
  have he : D.red ∘ R.v = fun i => aeval R.T (R.p i) := funext R.reduce
  simp only [map_pow,compatible,he] at h
  have hl := rank D A S _ (many_values R.free R.p R.nz R.strict) (products_mem _ _ hk h)
  simpa [Index,Fintype.card_option] using hl

end BeyondBox.Size
