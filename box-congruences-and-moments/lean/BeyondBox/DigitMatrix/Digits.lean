module

public import BeyondBox.DigitMatrix.Product
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Nested coordinate counts, prefix bounds and digit maps
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DigitMatrix

variable {m n : ℕ}

/-- Number of levels preceding the first occurrence of a coordinate. -/
def delay (S : Fin n → Finset (Fin m)) (i : Fin m) :=
  (univ.filter (fun k => i ∉ S k)).card

theorem delay_le (S : Fin n → Finset (Fin m)) (i : Fin m) : delay S i ≤ n := by
  simpa [delay] using (card_le_univ (univ.filter fun k => i ∉ S k))

theorem notMem_iff_lt_delay {S : Fin n → Finset (Fin m)} (hS : Monotone S)
    (k : Fin n) (i : Fin m) : i ∉ S k ↔ k.val < delay S i := by
  constructor
  · intro hi
    have hin : Iic k ⊆ univ.filter (fun j => i ∉ S j) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, fun h => hi (hS (mem_Iic.mp hj) h)⟩
    have := card_le_card hin
    rw [Fin.card_Iic] at this
    exact this
  intro h hi
  have hin : univ.filter (fun j => i ∉ S j) ⊆ Iio k := by
    intro j hj
    exact mem_Iio.mpr (lt_of_not_ge fun hkj => (mem_filter.mp hj).2 (hS hkj hi))
  have := card_le_card hin
  rw [Fin.card_Iio] at this
  exact h.not_ge this

theorem sum_delay (S : Fin n → Finset (Fin m)) :
    ∑ i, delay S i = ∑ k, (m - (S k).card) := by
  simp only [delay, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← sum_filter, ← card_eq_sum_ones]
  have he : (univ.filter (fun i => i ∉ S k)) = univ \ S k := by ext; simp
  rw [he, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ← card_eq_sum_ones]

end BeyondBox.DigitMatrix

end

noncomputable section

open Finset Function
open scoped Classical

namespace BeyondBox.DigitMatrix

variable {D : Type*} [Fintype D] {m n : ℕ}

/-- Uniform prefix condition, including the empty prefix. -/
def PrefixBound (wp : (Fin n → D) → ℝ) (C h : ℝ) : Prop :=
  ∀ t : ℕ, t ≤ n → ∀ w : Fin n → D,
    (∑ u with (∀ i : Fin n, i.val < t → u i = w i), wp u) ≤ C * Real.exp (-h * (t : ℝ))

/-- Digit or first difference, with the first digit unchanged. -/
def entry (v : D ↪ ℝ) (dif : Bool) (w : Fin n → D) (k : Fin n) : ℝ :=
  v (w k) - if hk : dif = true ∧ 0 < k.val then
    v (w ⟨k.val - 1, by omega⟩) else 0

/-- The transformed column of a matrix with one path in each row. -/
def V (v : D ↪ ℝ) (dif : Bool) (w : Fin m → Fin n → D) (k : Fin n) (i : Fin m) : ℝ :=
  entry v dif (w i) k

/-- A finite real alphabet admits a uniform positive separation. -/
theorem digit_gap (v : D ↪ ℝ) : ∃ Δ : ℝ, 0 < Δ ∧ ∀ d e, d ≠ e → Δ ≤ |v d - v e| := by
  let A := univ.filter (fun z : D × D => z.1 ≠ z.2)
  let g (z : D × D) := |v z.1 - v z.2|
  rcases A.eq_empty_or_nonempty with he | ha
  · refine ⟨1, one_pos, ?_⟩
    intro d e hde
    have hm : (d, e) ∈ A := mem_filter.mpr ⟨mem_univ _, hde⟩
    rw [he] at hm
    exact False.elim (notMem_empty _ hm)
  obtain ⟨z, hz, hmin⟩ := exists_min_image A g ha
  exact ⟨g z, abs_pos.mpr (sub_ne_zero.mpr (v.injective.ne (mem_filter.mp hz).2)),
    fun d e hde => hmin (d, e) (mem_filter.mpr ⟨mem_univ _, hde⟩)⟩

/-- A common finite dictionary for the two models and the initial column. -/
def dictionary (m : ℕ) (v : D ↪ ℝ) : Finset (Fin m → ℝ) :=
  Fintype.piFinset fun _ => univ.image v ∪
    (univ : Finset (D × D)).image (fun p => v p.1 - v p.2)

theorem V_mem_dictionary (v : D ↪ ℝ) (dif : Bool) (w : Fin m → Fin n → D) (k : Fin n) :
    V v dif w k ∈ dictionary m v := by
  apply Fintype.mem_piFinset.mpr
  intro i
  unfold V entry
  split
  · exact mem_union_right _ (mem_image.mpr ⟨(w i k, w i ⟨k.val - 1, by omega⟩), mem_univ _, rfl⟩)
  rw [sub_zero]
  exact mem_union_left _ (mem_image.mpr ⟨w i k, mem_univ _, rfl⟩)

omit [Fintype D] in
theorem entry_injective (v : D ↪ ℝ) (dif : Bool) (k : Fin n) (u w : Fin n → D)
    (hp : ∀ i : Fin n, i < k → u i = w i) (he : entry v dif u k = entry v dif w k) :
    u k = w k := by
  unfold entry at he
  split at he
  · rename_i hk
    rw [hp ⟨k.val - 1, by omega⟩ (by change k.val - 1 < k.val; omega)] at he
    apply v.injective; linarith
  apply v.injective; linarith

theorem PrefixBound.atom {wp : (Fin n → D) → ℝ} {C h : ℝ}
    (hp : PrefixBound wp C h) (w : Fin n → D) :
    wp w ≤ C * Real.exp (-h * n) := by
  have hx (u : Fin n → D) : (∀ i : Fin n, i.val < n → u i = w i) ↔ u = w :=
    ⟨fun h => funext fun i => h i i.isLt, by rintro rfl i _; rfl⟩
  simpa only [sum_filter, hx, sum_ite_eq', mem_univ, ite_true] using hp n le_rfl w

end BeyondBox.DigitMatrix
