module

public import BeyondBox.TwistAsymptotic.Orbit
public import BeyondBox.TwistAsymptotic.Scale
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.SDiff

/-!
# Comparing twists with directions using rational-line rigidity
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- Counts of directions and of the nonempty rows. -/
def directions (D : Finset ℕ) (S : ℕ → Finset ℚ) : ℝ := ∑ d ∈ D, ((S d).card : ℝ)

def twists (D : Finset ℕ) (S : ℕ → Finset ℚ) : ℝ :=
  ∑ d ∈ D, if (S d).Nonempty then (1 : ℝ) else 0

theorem twists_mono {D : Finset ℕ} {S T : ℕ → Finset ℚ}
    (h : ∀ d ∈ D, S d ⊆ T d) : twists D S ≤ twists D T := by
  apply sum_le_sum
  intro d hd
  by_cases hs : (S d).Nonempty
  · simp [hs, hs.mono (h d hd)]
  · simp only [ite_eq_right hs]
    split <;> norm_num

theorem row_lower {A B : ℚ} {R S : Finset ℚ} (hR : RootSet A B R)
    (h : Eligible A B R S) :
    ((R.card + 1 : ℕ) : ℝ) * (if S.Nonempty then 1 else 0) ≤ (S.card : ℝ) := by
  split
  · rename_i hs
    obtain ⟨x, hx⟩ := hs
    rw [mul_one, ← orbit_card hR h hx]
    exact_mod_cast card_le_card (orbit_subset h hx)
  · rw [mul_zero]
    positivity

theorem count_lower {A B : ℚ} {R : Finset ℚ} {D : Finset ℕ} {S : ℕ → Finset ℚ}
    (hR : RootSet A B R) (h : ∀ d ∈ D, Eligible A B R (S d)) :
    ((R.card + 1 : ℕ) : ℝ) * twists D S ≤ directions D S := by
  rw [twists, directions, mul_sum]
  exact sum_le_sum fun d hd => row_lower hR (h d hd)

/-- Pairs with prescribed square parts that do not lie on any rational line.
A uniform geometric bound also includes nonrational lines with a rational point. -/
def offPairs (A B : ℚ) (S : Finset ℚ) (m : ℚ → ℕ) (k l : ℕ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S,
    if m x = k ∧ m y = l ∧ ¬ OnLine A B ((l : ℚ) / k) x y then (1 : ℝ) else 0

theorem offPairs_nonneg (A B : ℚ) (S : Finset ℚ) (m : ℚ → ℕ) (k l : ℕ) :
    0 ≤ offPairs A B S m k l := by
  unfold offPairs
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

private theorem row_excess {A B : ℚ} {R S : Finset ℚ} {m : ℚ → ℕ} {M : Finset ℕ}
    (hs : SimpleRoots A B) (hR : RootSet A B R) (h : Eligible A B R S)
    (hm : ∀ x ∈ S, m x ∈ M ∧ m x ≠ 0) {x : ℚ} (hx : x ∈ S) :
    ((S \ orbit A R x).card : ℝ) ≤ ∑ k ∈ M, ∑ l ∈ M, offPairs A B S m k l := by
  let C (y : ℚ) (l : ℕ) : ℝ :=
    if m x = m x ∧ m y = l ∧ ¬ OnLine A B ((l : ℚ) / m x) x y then 1 else 0
  have hc (y : ℚ) (l : ℕ) : 0 ≤ C y l := by unfold C; split <;> norm_num
  calc
    _ = ∑ _y ∈ S \ orbit A R x, (1 : ℝ) := by simp
    _ ≤ ∑ y ∈ S \ orbit A R x, ∑ l ∈ M, C y l := by
      apply sum_le_sum
      intro y hy
      obtain ⟨hy, hyo⟩ := mem_sdiff.mp hy
      have hu : (m y : ℚ) / m x ≠ 0 :=
        div_ne_zero (by exact_mod_cast (hm y hy).2) (by exact_mod_cast (hm x hx).2)
      have hn : ¬ OnLine A B ((m y : ℚ) / m x) x y :=
        fun ho => hyo (line_mem_orbit hs hR hu (h x hx).1 ho)
      calc
        _ = C y (m y) := by simp [C, hn]
        _ ≤ _ := single_le_sum (fun l _ => hc y l) (hm y hy).1
    _ ≤ ∑ y ∈ S, ∑ l ∈ M, C y l :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun y _ _ => sum_nonneg fun l _ => hc y l)
    _ = ∑ l ∈ M, ∑ y ∈ S, C y l := sum_comm
    _ ≤ ∑ l ∈ M, offPairs A B S m (m x) l := by
      apply sum_le_sum
      intro l _
      unfold offPairs
      refine single_le_sum (f := fun z => ∑ y ∈ S,
        if m z = m x ∧ m y = l ∧ ¬ OnLine A B ((l : ℚ) / m x) z y then (1 : ℝ) else 0) ?_ hx
      exact fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
    _ ≤ _ := single_le_sum (fun k _ => sum_nonneg fun l _ => offPairs_nonneg A B S m k l)
      (hm x hx).1

theorem row_upper {A B : ℚ} {R S : Finset ℚ} {m : ℚ → ℕ} {M : Finset ℕ}
    (hs : SimpleRoots A B) (hR : RootSet A B R) (h : Eligible A B R S)
    (hm : ∀ x ∈ S, m x ∈ M ∧ m x ≠ 0) :
    (S.card : ℝ) ≤ ((R.card + 1 : ℕ) : ℝ) * (if S.Nonempty then 1 else 0) +
      ∑ k ∈ M, ∑ l ∈ M, offPairs A B S m k l := by
  split
  · rename_i hS
    obtain ⟨x, hx⟩ := hS
    rw [mul_one, ← orbit_card hR h hx]
    have he : (orbit A R x).card + (S \ orbit A R x).card = S.card := by
      rw [card_sdiff_of_subset (orbit_subset h hx), Nat.add_sub_of_le (card_le_card (orbit_subset h hx))]
    conv_lhs => rw [← he, Nat.cast_add]
    exact add_le_add le_rfl (row_excess hs hR h hm hx)
  · rename_i hS
    rw [not_nonempty_iff_eq_empty.mp hS, card_empty, Nat.cast_zero, mul_zero, zero_add]
    exact sum_nonneg fun k _ => sum_nonneg fun l _ => offPairs_nonneg _ _ _ _ k l

end BeyondBox.TwistAsymptotic
