module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# Rectangular levels and a uniform comparison of coordinate boxes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DoublePell

variable {α a b x X : ℝ} {m n r s M : ℕ}

/-- The energy at a lattice point. Positivity is enforced by the level set. -/
def level (α : ℝ) (m n : ℕ) : ℝ := α * (m : ℝ) ^ 2 + (n : ℝ) ^ 2

/-- Every energy is simple at irrational aspect ratio. -/
theorem level_inj (hi : Irrational α) (he : level α m n = level α r s) :
    (m, n) = (r, s) := by
  unfold level at he
  have hm : m = r := by
    by_contra hne
    have hsq : (m : ℤ) ^ 2 - (r : ℤ) ^ 2 ≠ 0 := by
      intro h
      have h' : (m : ℤ) ^ 2 = (r : ℤ) ^ 2 := sub_eq_zero.mp h
      apply hne
      exact_mod_cast (sq_eq_sq₀ (Int.natCast_nonneg m) (Int.natCast_nonneg r)).mp h'
    apply (hi.mul_intCast hsq).ne_int ((s : ℤ)^2 - (n : ℤ)^2)
    push_cast
    linear_combination he
  subst r
  have hn : n = s := by
    have h' := add_left_cancel he
    exact_mod_cast (sq_eq_sq₀ (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg s)).mp h'
  rw [hn]

def IsLevel (α x : ℝ) : Prop := ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ level α m n = x

/-- Distinct energies with both coordinates in `[1,M]`. -/
def box (α : ℝ) (M : ℕ) : Finset ℝ :=
  (Icc 1 M ×ˢ Icc 1 M).image (fun p => level α p.1 p.2)

theorem mem_box : x ∈ box α M ↔
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m ≤ M ∧ n ≤ M ∧ level α m n = x := by
  simp only [box, mem_image, Prod.exists, mem_product, mem_Icc]
  constructor
  · rintro ⟨m,n,⟨⟨hm,hM⟩,hn,hN⟩,hx⟩
    exact ⟨m,n,hm,hn,hM,hN,hx⟩
  · rintro ⟨m,n,hm,hn,hM,hN,hx⟩
    exact ⟨m,n,⟨⟨hm,hM⟩,hn,hN⟩,hx⟩

theorem card_box (hi : Irrational α) (M : ℕ) : (box α M).card = M ^ 2 := by
  unfold box
  rw [card_image_of_injective _ (by
    rintro ⟨m,n⟩ ⟨r,s⟩ h
    exact level_inj hi h), card_product]
  simp [Nat.card_Icc, pow_two]

theorem level_le (hα : 0 < α) (hb : α ≤ b) (hm : (m : ℝ) ≤ X) (hn : (n : ℝ) ≤ X) :
    level α m n ≤ (b+1) * X ^ 2 := by
  unfold level
  rw [add_mul, one_mul]
  exact add_le_add (mul_le_mul hb (pow_le_pow_left₀ (by positivity) hm 2)
    (sq_nonneg _) (hα.le.trans hb)) (pow_le_pow_left₀ (by positivity) hn 2)

theorem box_level_le (hα : 0 < α) (hb : α ≤ b) (hx : x ∈ box α M) :
    x ≤ (b+1) * (M : ℝ) ^ 2 := by
  obtain ⟨_,_,_,_,hm,hn,rfl⟩ := mem_box.mp hx
  exact level_le hα hb (by exact_mod_cast hm) (by exact_mod_cast hn)

/-- A uniform box enlargement valid on every compact interval of positive ratios. -/
theorem exists_enlargement (ha : 0 < a) (b : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {α X : ℝ} {m n : ℕ}, a ≤ α → 0 ≤ X →
      level α m n ≤ (b+1) * X ^ 2 →
      (m : ℝ) ≤ L * X ∧ (n : ℝ) ≤ L * X := by
  let L := max 1 (max ((b+1)/a) (b+1))
  have hL : 1 ≤ L := le_max_left _ _
  have hL2 : max ((b+1)/a) (b+1) ≤ L ^ 2 :=
    (le_max_right 1 _).trans (by change L ≤ L ^ 2; nlinarith)
  have haL : b+1 ≤ L ^ 2 * a :=
    (div_le_iff₀ ha).mp ((le_max_left _ _).trans hL2)
  have hbL : b+1 ≤ L ^ 2 := (le_max_right _ _).trans hL2
  refine ⟨L,hL,?_⟩
  intro α X m n hα hX he
  unfold level at he
  have hLX : 0 ≤ L * X := mul_nonneg (by linarith) hX
  constructor
  · apply le_of_sq_le_sq _ hLX
    rw [mul_pow]
    apply (mul_le_mul_iff_right₀ ha).mp
    calc
      a * (m : ℝ) ^ 2 ≤ α * (m : ℝ) ^ 2 + (n : ℝ)^2 :=
        (mul_le_mul_of_nonneg_right hα (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))
      _ ≤ (b + 1) * X ^ 2 := he
      _ ≤ L ^ 2 * a * X ^ 2 := mul_le_mul_of_nonneg_right haL (sq_nonneg _)
      _ = a * (L ^ 2 * X ^ 2) := by ring
  · apply le_of_sq_le_sq _ hLX
    rw [mul_pow]
    exact (le_add_of_nonneg_left (mul_nonneg (ha.le.trans hα) (sq_nonneg _))).trans
      (he.trans (mul_le_mul_of_nonneg_right hbL (sq_nonneg _)))

end BeyondBox.DoublePell
