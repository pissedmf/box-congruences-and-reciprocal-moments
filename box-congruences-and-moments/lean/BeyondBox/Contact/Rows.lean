module

public import BeyondBox.Contact.Descent

/-!
# Reading the leading direction in the finite Taylor tables
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Clustered BoxMoments.Dimension BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Contact

variable {k F α ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
  {Λ : Finset (ι → ℕ)} {K N : ℕ} {S : Site k F α Λ K N} {p : Fin S.s}
  {L : Type} [Field L] {D : Scale L} {f : k →+* L} {y : Variables S.n → L}
  {θ u : ι → ℝ} {v : ℝ} {x : Variables S.n → k}

section Rows

variable {n : ι → ℕ}

theorem coordinate {E : Type*} [Field E] [DecidableEq ι] (f : k →+* E) (y : Variables n → E)
    (i : ι) (c : Fin (n i) → k) :
    ∑ a, y a * f (pack (n := n) (Pi.single i c) a) =
      ∑ j, y ⟨i,j⟩ * f (c j) := by
  rw [Fintype.sum_sigma,sum_eq_single i]
  · simp [pack]
  · intro j _ hj
    simp [pack,Pi.single_eq_of_ne hj]
  simp

theorem read (hl : Leading D f y v x) (T : Table S p)
    (i : ι) (r : ℕ) (h : (T.read (RingHom.id k) x i).coeff r ≠ 0) :
    D.Exact ((T.read f y i).coeff r) (-v) := by
  let c (j) := (T.b i j).coeff r
  have he := hl (pack (n := S.n) (Pi.single i c))
  rw [coordinate f y i c,show ∑ a, x a * pack (n := S.n) (Pi.single i c) a =
      ∑ j, x ⟨i,j⟩ * c j from coordinate (RingHom.id k) x i c] at he
  rw [Table.read,linear_coeff] at h ⊢
  exact he h

end Rows

/-- Keep exactly the coordinates with the chosen threshold. -/
def keep {R : Type*} [Zero R] {n : ι → ℕ} (θ : ι → ℝ) (a : ℝ)
    (z : Variables n → R) (j : Variables n) := if θ j.1 = a then z j else 0

theorem unmask {a : ℝ} (T : Table S p) (i : ι) (r : ℕ)
    (h : D.Exact ((T.read f (keep θ a y) i).coeff r) (-v)) :
    θ i = a ∧ D.Exact ((T.read f y i).coeff r) (-v) := by
  by_cases he : θ i = a
  · exact ⟨he,by simpa [Table.read,keep,he] using h⟩
  exact False.elim (h.nz (by simp [Table.read,keep,he,Clustered.linear]))

end BeyondBox.Contact
