module

public import BeyondBox.Curves.Sumsets

/-!
# A common alphabet for bounded nonnegative coordinate changes

The cost involves the doubling constant and the sum of the
coefficients, independently of the characteristic.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.Slicing

open scoped Pointwise

variable {ι F : Type*} [Fintype ι] [AddCommGroup F] [DecidableEq F]
  {A : Finset F} {m : ℕ} {K : ℝ}

def alphabet (m : ℕ) (A : Finset F) := m • insert 0 A

theorem contains (hm : m ≠ 0) : A ⊆ alphabet m A :=
  (subset_insert _ _).trans (subset_nsmul (mem_insert_self _ _) hm)

theorem member (c : ι → ℕ) (hc : ∑ i, c i ≤ m) {x : ι → F} (hx : ∀ i, x i ∈ A) :
    ∑ i, c i • x i ∈ alphabet m A := by
  have h (s : Finset ι) : ∑ i ∈ s, c i • x i ∈ (∑ i ∈ s, c i) • insert 0 A := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi,add_smul]
      exact add_mem_add (nsmul_mem_nsmul (mem_insert_of_mem (hx i))) ih
  exact nsmul_subset_nsmul_right (mem_insert_self _ _) hc (h univ)

theorem insert_growth (ha : A.Nonempty) (hK : 0 ≤ K)
    (hd : ((A+A).card : ℝ) ≤ K * A.card) :
    (((insert 0 A + insert 0 A).card) : ℝ) ≤ (K+2) * (insert 0 A).card := by
  have h : insert 0 A + insert 0 A ⊆ (A+A) ∪ insert 0 A := by
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp hx
    rcases mem_insert.mp hy with rfl|hy
    · rw [zero_add]; exact mem_union_right _ hz
    rcases mem_insert.mp hz with rfl|hz
    · rw [add_zero]; exact mem_union_right _ (mem_insert_of_mem hy)
    exact mem_union_left _ (add_mem_add hy hz)
  have hl := card_le_card (subset_insert (0 : F) A)
  have hu := (card_le_card h).trans (card_union_le _ _)
  have h₁ : (A.card : ℝ) ≤ (insert 0 A).card := Nat.cast_le.mpr hl
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr hu
  rw [Nat.cast_add] at h₂
  have : (1 : ℝ) ≤ A.card := Nat.one_le_cast.mpr ha.card_pos
  have hx := mul_le_mul_of_nonneg_left h₁ hK
  linarith

def cost (K : ℝ) (m : ℕ) := 2 * (K+2)^m

theorem size (ha : A.Nonempty) (hK : 0 ≤ K) (hd : ((A+A).card : ℝ) ≤ K * A.card) (m : ℕ) :
    ((alphabet m A).card : ℝ) ≤ cost K m * A.card := by
  have h : ((insert 0 A).card : ℝ) ≤ 2 * A.card := by
    have he := card_insert_le (0 : F) A
    have := ha.card_pos
    exact_mod_cast (show (insert 0 A).card ≤ 2 * A.card by omega)
  refine (Curves.growth (insert_nonempty _ _) (insert_growth ha hK hd) m).trans ?_
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by unfold cost; ring)

theorem doubling (ha : A.Nonempty) (hK : 0 ≤ K) (hd : ((A+A).card : ℝ) ≤ K * A.card)
    (hm : m ≠ 0) :
    (((alphabet m A + alphabet m A).card) : ℝ) ≤ cost K (m+m) * (alphabet m A).card := by
  rw [show alphabet m A + alphabet m A = alphabet (m+m) A from (add_smul _ _ _).symm]
  exact (size ha hK hd _).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (contains hm))) (by unfold cost; positivity))

end BeyondBox.Slicing
