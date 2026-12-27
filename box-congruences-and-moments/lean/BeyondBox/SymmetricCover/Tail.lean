module

public import BeyondBox.SymmetricCover.Progressions
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# An elementary summation bound beyond the prime cutoff
-/

@[expose] public section

noncomputable section

open Finset Set
open scoped Classical

namespace BeyondBox.SymmetricCover

theorem high_x {p : ℝ} (hp : 100000 < p) :
    localX p ∈ Icc (0 : ℝ) (1 / 5) ∧ localX p ^ 50 ≤ 1 / p ^ 7 := by
  have h : 0 < p := by linarith
  have hx := localX_pos h
  have h₁ : localX p ≤ 1 / 5 := by
    rw [← pow_le_pow_iff_left₀ hx.le (by norm_num : (0 : ℝ) ≤ 1 / 5)
      (by decide : (7 : ℕ) ≠ 0), localX_seven h]
    rw [← one_div]
    exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100000) hp.le).trans (by norm_num)
  refine ⟨⟨hx.le, h₁⟩, ?_⟩
  calc
    localX p ^ 50 ≤ localX p ^ (7 * 7) :=
      pow_le_pow_of_le_one hx.le (by linarith) (by decide)
    _ = _ := by rw [pow_mul, localX_seven h, inv_pow, one_div]

private def reserve (n : ℕ) : ℝ := 100000000 / (100000 + (n : ℝ)) ^ 6
private def gap (n : ℕ) : ℝ := reserve n - reserve (n + 1)

private theorem gap_bound (n : ℕ) :
    (100000000 : ℝ) / (100000 + (n : ℝ) + 1) ^ 7 ≤ gap n := by
  unfold gap reserve
  push_cast
  rw [← add_assoc]
  generalize h : 100000 + (n : ℝ) = x
  have hx : 0 < x := by rw [← h]; positivity
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem gap_nonneg (n : ℕ) : 0 ≤ gap n :=
  le_trans (by positivity) (gap_bound n)

private theorem gap_bound_sum (n : ℕ) :
    (∑ k ∈ range n, gap k) ≤ 1 / (10 : ℝ) ^ 22 := by
  unfold gap
  rw [sum_range_sub']
  have hz : reserve 0 = 1 / (10 : ℝ) ^ 22 := by norm_num [reserve]
  rw [hz]
  exact sub_le_self _ (by unfold reserve; positivity)

/-- Any subcollection above the cutoff, with arbitrary signs. -/
theorem log_tail {ι : Type*} (N : ι → ℕ) (hN : Function.Injective N)
    (hp : ∀ i, 100000 < N i) (g : ι → ℝ)
    (he : ∀ i, |g i| ≤ 100000000 * localX (N i) ^ 50) :
    Summable g ∧ |∑' i, g i| ≤ 1 / (10 : ℝ) ^ 22 := by
  let f (i : ι) := N i - 100001
  have hi : Function.Injective f := by
    intro i j h
    apply hN
    unfold f at h
    have hi := hp i
    have hj := hp j
    omega
  have hgap (i : ι) : |g i| ≤ gap (f i) := by
    have h := high_x (p := N i) (by exact_mod_cast hp i)
    have e : (N i : ℝ) = 100000 + (f i : ℝ) + 1 := by
      exact_mod_cast (show N i = 100000 + f i + 1 by unfold f; have := hp i; omega)
    refine (he i).trans ((mul_le_mul_of_nonneg_left h.2 (by norm_num : (0 : ℝ) ≤ 100000000)).trans ?_)
    rw [e, mul_one_div]
    exact gap_bound _
  have hs := summable_of_sum_range_le gap_nonneg gap_bound_sum
  have ha : Summable (fun i => |g i|) := (hs.comp_injective hi).of_nonneg_of_le
    (fun _ => abs_nonneg _) hgap
  have hg : Summable g := summable_abs_iff.mp ha
  have h_abs : |∑' i, g i| ≤ ∑' i, |g i| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hg.norm
  refine ⟨hg, h_abs.trans ?_⟩
  exact (ha.tsum_le_tsum_of_inj f hi (fun a _ => gap_nonneg a) hgap hs).trans
    (hs.tsum_le_of_sum_range_le gap_bound_sum)

theorem tail_factor {ι : Type*} (N : ι → ℕ) (hN : Function.Injective N)
    (hp : ∀ i, 100000 < N i) (f : ι → ℝ) (hpos : ∀ i, 0 < f i)
    (he : ∀ i, |Real.log (f i)| ≤ 100000000 * localX (N i) ^ 50) :
    Multipliable f ∧ 0 < (∏' i, f i) ∧ |Real.log (∏' i, f i)| ≤ 1 / (10 : ℝ) ^ 22 := by
  obtain ⟨hs, h⟩ := log_tail N hN hp (fun i => Real.log (f i)) he
  refine ⟨Real.multipliable_of_summable_log hpos hs, ?_⟩
  rw [← Real.rexp_tsum_eq_tprod hpos hs, Real.log_exp]
  exact ⟨Real.exp_pos _, h⟩

end BeyondBox.SymmetricCover
