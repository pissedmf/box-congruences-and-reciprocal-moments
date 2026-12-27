module

public import BeyondBox.MarkedComparison.Dyadic

/-!
# A common finite cover by shifted dyadic windows
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

def starts (a : ℝ) (n : ℕ) := (range n).image fun i => a * 2^i

theorem starts_card_le (a : ℝ) (n : ℕ) : (starts a n).card ≤ n :=
  card_image_le.trans_eq (card_range n)

theorem starts_bound {a x : ℝ} {n : ℕ} (ha : 0 < a) (hx : x ∈ starts a n) :
    a ≤ x ∧ 2 * x ≤ a * 2^n := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  refine ⟨le_mul_of_one_le_right ha.le (one_le_pow₀ (by norm_num)),?_⟩
  rw [mul_left_comm, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (mem_range.mp hi)) ha.le

theorem starts_upper {a : ℝ} {n X : ℕ} {s : ℤ} (ha : 0 < a)
    (hX : a * 2^n ≤ (X:ℝ) + s) (m : ℕ) (x : ℝ) (hx : x ∈ starts a n)
    (h : dyadic s x m) : m ≤ X := by
  have ht := h.2.trans ((starts_bound ha hx).2.trans hX)
  exact_mod_cast (show (m:ℝ) ≤ X by linarith)

private theorem starts_lt {a : ℝ} {i j : ℕ} (ha : 0 < a) (h : i < j) :
    2 * (a * 2^i) ≤ a * 2^j := by
  rw [mul_left_comm,← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) ha.le

theorem starts_disjoint {a : ℝ} {n : ℕ} (s : ℤ) (ha : 0 < a)
    (m : ℕ) (x : ℝ) (hx : x ∈ starts a n) (y : ℝ) (hy : y ∈ starts a n)
    (h : dyadic s x m) (g : dyadic s y m) : x = y := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  rcases lt_trichotomy i j with he | he | he
  · exact (g.1.not_ge (h.2.trans (starts_lt ha he))).elim
  · rw [he]
  · exact (h.1.not_ge (g.2.trans (starts_lt ha he))).elim

theorem starts_cover {a : ℝ} {n m : ℕ} {s : ℤ}
    (h : a < (m:ℝ) + s ∧ (m:ℝ) + s ≤ a * 2^n) :
    ∃ x ∈ starts a n, dyadic s x m := by
  induction n with
  | zero => rw [pow_zero,mul_one] at h; exact (h.1.not_ge h.2).elim
  | succ n ih =>
    by_cases he : (m:ℝ) + s ≤ a * 2^n
    · obtain ⟨x,hx,hd⟩ := ih ⟨h.1,he⟩
      exact ⟨x,image_subset_image (range_mono (Nat.le_succ n)) hx,hd⟩
    · refine ⟨a*2^n,mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_self _)),lt_of_not_ge he,?_⟩
      rw [mul_left_comm,← pow_succ']
      exact h.2

theorem starts_sum {a C : ℝ} {n : ℕ} (ha : 0 < a) (hC : 0 ≤ C)
    {E : ℝ → ℝ} (h : ∀ x ∈ starts a n, E x ≤ C * x) :
    ∑ x ∈ starts a n, E x ≤ C * (a * 2^n) := by
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hC
  clear h
  induction n with
  | zero => simp [starts,ha.le]
  | succ n ih =>
    have he : a * 2^n ∉ starts a n := by
      intro hx
      have := (starts_bound ha hx).2
      linarith [show 0 < a * 2^n by positivity]
    have hi : starts a (n+1) = insert (a * 2^n) (starts a n) := by
      rw [starts,starts,range_add_one,image_insert]
    rw [hi,sum_insert he,pow_succ]
    linarith

end BeyondBox.MarkedComparison
