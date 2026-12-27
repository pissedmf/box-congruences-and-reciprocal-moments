module

public import BeyondBox.SiftTuples.Relative
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import BeyondBox.SiftTuples.Local
public import BeyondBox.SiftTuples.Omitted
public import BeyondBox.SiftTuples.Reciprocal

/-!
# Uniform passage from finite local factors to their Euler product
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

open Filter Topology

/-- A finite tail bound, applicable to both kinds of Euler factors. -/
def EulerTail (f : ℕ → ℝ) (w : ℕ) (B : ℝ) : Prop :=
  ∀ S : Finset ℕ, (∀ n ∈ S, w < n) → (∑ n ∈ S, |f n - 1|) ≤ B

theorem EulerTail.summable {f : ℕ → ℝ} {w : ℕ} {B : ℝ} (h : EulerTail f w B) :
    Summable (fun n => ‖f n - 1‖) := by
  simp only [Real.norm_eq_abs]
  let W := range (w+1)
  refine summable_of_sum_le (c := B + ∑ n ∈ W, |f n - 1|) (fun _ => abs_nonneg _) ?_
  intro S
  have hs : S ⊆ S ∪ W := subset_union_left
  have hw : W ⊆ S ∪ W := subset_union_right
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans ?_
  rw [← sum_sdiff hw]
  refine add_le_add (h _ ?_) le_rfl
  intro n hn
  have hx : n ∉ range (w+1) := (mem_sdiff.mp hn).2
  exact Nat.lt_of_not_ge (fun h' => hx (mem_range.mpr (Nat.lt_succ_of_le h')))

theorem EulerTail.multipliable {f : ℕ → ℝ} {w : ℕ} {B : ℝ} (h : EulerTail f w B) :
    Multipliable f := by
  have hm := multipliable_one_add_of_summable h.summable
  have he : (fun n => 1 + (f n - 1)) = f := by funext n; ring
  rwa [he] at hm

theorem EulerTail.error {f : ℕ → ℝ} {w : ℕ} {B : ℝ} (h : EulerTail f w B) (hb : B ≤ 1/2) :
    |(∏' n, f n) - ∏ n ∈ range (w+1), f n| ≤ (2 * B) * |∏ n ∈ range (w+1), f n| := by
  let W := range (w+1)
  have ht : Tendsto (fun S : Finset ℕ => ∏ n ∈ S, f n) atTop (𝓝 (∏' n, f n)) :=
    h.multipliable.hasProd
  have ht' := (ht.sub (tendsto_const_nhds (x := ∏ n ∈ W, f n))).abs
  refine le_of_tendsto ht' (eventually_atTop.mpr ⟨W, fun S hs => ?_⟩)
  have h₀ : ∑ n ∈ S \ W, |f n - 1| ≤ B := by
    refine h _ fun n hn => ?_
    have hx : n ∉ range (w+1) := (mem_sdiff.mp hn).2
    exact Nat.lt_of_not_ge (fun h' => hx (mem_range.mpr (Nat.lt_succ_of_le h')))
  have hp := relative_product (S \ W) f (fun _ => 1) (fun n => |f n - 1|)
    (fun _ _ => zero_le_one) (fun _ _ => abs_nonneg _) (fun _ _ => by rw [mul_one]) (h₀.trans hb)
  rw [prod_const_one, mul_one] at hp
  change |(∏ n ∈ S, f n) - ∏ n ∈ W, f n| ≤ _
  rw [← prod_sdiff hs, ← sub_one_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hp.trans
    (mul_le_mul_of_nonneg_left h₀ (by norm_num))) (abs_nonneg _)

end BeyondBox.SiftTuples

/-!
# The uniform tails of the integer weight and the singular series
-/

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

/-- Integer weight in the model with all its prime factors. -/
def model (N : ℕ) (s : ℤ) := ∏' p, weightFactor N s p

def singularSeries (q : ℕ) (s : ℤ) (n : ℕ) :=
  if q.Coprime s.natAbs then ∏' p, singularFactor q s n p else 0

def eulerError (w r : ℕ) (B : ℝ) : ℝ := (2 * (r:ℝ) + B) / (w:ℝ)

/-- At most r large exceptional primes can divide an integer below `2^r`.
The remaining prime factors have a summable quadratic error. -/
theorem prime_tail {f : ℕ → ℝ} {w r d : ℕ} {B : ℝ}
    (hw : 0 < w) (hd : 0 < d) (hr : d < 2 ^ r) (hB : 0 ≤ B)
    (hf : ∀ p, ¬Nat.Prime p → f p = 1)
    (he : ∀ p, Nat.Prime p → w < p → p ∣ d → |f p - 1| ≤ 2 / (p:ℝ))
    (hn : ∀ p, Nat.Prime p → w < p → ¬p ∣ d → |f p - 1| ≤ B / (p:ℝ)^2) :
    EulerTail f w (eulerError w r B) := by
  intro S hs
  let D := S.filter fun p => Nat.Prime p ∧ p ∣ d
  have hD : D ⊆ S := filter_subset _ _
  have hm : D.card < r := divisor_count (fun _ h => (mem_filter.mp h).2.1)
    hd hr (fun _ h => (mem_filter.mp h).2.2)
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have h₁ : (∑ p ∈ D, |f p - 1|) ≤ (r:ℝ) * (2 / (w:ℝ)) := by
    refine le_trans (b := ∑ _p ∈ D, 2 / (w:ℝ)) ?_ ?_
    · refine sum_le_sum fun p h => ?_
      obtain ⟨hp, hpr, hdiv⟩ := mem_filter.mp h
      exact (he p hpr (hs p hp) hdiv).trans (div_le_div_of_nonneg_left
        (by norm_num) hw' (by exact_mod_cast (hs p hp).le))
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm.le) (by positivity)
  have h₂ : (∑ p ∈ S \ D, |f p - 1|) ≤ B * (1 / (w:ℝ)) := by
    have ht := square_tail (S := S \ D) hw fun p h => hs p (mem_sdiff.mp h).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hB)
    rw [mul_sum]
    refine sum_le_sum fun p h => ?_
    obtain ⟨hp, hnd⟩ := mem_sdiff.mp h
    by_cases hpr : Nat.Prime p
    · rw [mul_one_div]
      exact hn p hpr (hs p hp) (fun hdiv => hnd (mem_filter.mpr ⟨hp,hpr,hdiv⟩))
    · rw [hf p hpr, sub_self, abs_zero]
      positivity
  rw [← sum_sdiff hD]
  exact (add_le_add h₂ h₁).trans_eq (by unfold eulerError; ring)

theorem shift_avoided {w p : ℕ} {s : ℤ} (hs : s ≠ 0) (hw : s.natAbs ≤ w) (hp : w < p) :
    ¬(p:ℤ) ∣ s := by
  intro h
  have hd : p ∣ s.natAbs := by
    obtain ⟨k,hk⟩ := h
    exact ⟨k.natAbs, by rw [hk, Int.natAbs_mul, Int.natAbs_natCast]⟩
  exact hp.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.mpr hs) hd).trans hw)

theorem weight_tail {N w r : ℕ} {s : ℤ} (hw : 0 < w) (hs : s ≠ 0) (hsw : s.natAbs ≤ w)
    (hn : 0 < N) (hr : N < 2 ^ r) :
    EulerTail (weightFactor N s) w (eulerError w r 4) := by
  refine prime_tail hw hn hr (by norm_num) (fun p h => by simp [weightFactor, h]) ?_ ?_
  · intro p hp h hdiv
    simpa [weightFactor, hp, shift_avoided hs hsw h, hdiv] using goodWeight_error hp
  · intro p hp h hdiv
    simpa [weightFactor, hp, shift_avoided hs hsw h, hdiv] using unitWeight_error hp

theorem series_tail {q w r : ℕ} {s : ℤ} (hw : 0 < w) (hs : s ≠ 0) (hsw : s.natAbs ≤ w)
    (hq : 0 < q) (hr : q < 2 ^ r) (n : ℕ) :
    EulerTail (singularFactor q s n) w (eulerError w r (2*n)) := by
  refine prime_tail hw hq hr (by positivity)
    (fun p h => by simp [singularFactor, h]) ?_ ?_
  · intro p hp _ hdiv
    simpa [singularFactor, hp, kind, hdiv, seriesFactor] using goodWeight_error hp
  · intro p hp h hdiv
    simpa [singularFactor, hp, kind, hdiv, shift_avoided hs hsw h] using series_regular_error hp n

end BeyondBox.SiftTuples
