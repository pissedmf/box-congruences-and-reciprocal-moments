module

public import BeyondBox.DyadicMax.Blocks

/-!
# Finite maxima and integrated dyadic block bounds
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DyadicMax

open Pairs.Variance

/-- Maximum over `0 ≤ n ≤ 2^a`, taken pointwise in the center. -/
def axisMax (a : ℕ) (F : ℕ → ℝ → ℝ) : ℝ → ℝ :=
  (range (2^a+1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero _)) F

/-- Maximum squared discrepancy over prefixes of one list. -/
def sqMax (a : ℕ) (F : ℕ → ℝ → ℝ) : ℝ → ℝ :=
  axisMax a (fun n y => (F n y)^2)

/-- Maximum squared discrepancy over both prefix indices. -/
def gridMax (a b : ℕ) (D : ℕ → ℕ → ℝ → ℝ) : ℝ → ℝ :=
  axisMax b (fun p => sqMax a (fun n => D n p))

variable {F : ℕ → ℝ → ℝ} {D : ℕ → ℕ → ℝ → ℝ} {a b n p : ℕ} {y : ℝ}

theorem le_axisMax (hn : n ≤ 2^a) : F n y ≤ axisMax a F y := by
  rw [axisMax, Finset.sup'_apply]
  exact le_sup' (fun n => F n y) (mem_range.mpr (Nat.lt_succ_of_le hn))

theorem axisMax_le {C : ℝ} (h : ∀ n ≤ 2^a, F n y ≤ C) : axisMax a F y ≤ C := by
  rw [axisMax, Finset.sup'_apply]
  exact sup'_le _ _ fun n hn => h n (Nat.le_of_lt_succ (mem_range.mp hn))

theorem le_sqMax (hn : n ≤ 2^a) : (F n y)^2 ≤ sqMax a F y :=
  le_axisMax (F := fun n y => (F n y)^2) hn

theorem le_gridMax (hn : n ≤ 2^a) (hp : p ≤ 2^b) : (D n p y)^2 ≤ gridMax a b D y :=
  (le_sqMax (F := fun n => D n p) hn).trans
    (le_axisMax (F := fun p => sqMax a (fun n => D n p)) hp)

theorem good_sq {f : ℝ → ℝ} (h : Good f) : Good (fun y => (f y)^2) := by
  simpa only [sq] using h.mul h

theorem good_axisMax (h : ∀ n, Good (F n)) (a : ℕ) : Good (axisMax a F) := by
  choose c hc using (fun n => (h n).2)
  have hs : (range (2^a+1)).Nonempty := nonempty_range_iff.mpr (Nat.succ_ne_zero _)
  refine ⟨Finset.measurable_sup' hs (fun n _ => (h n).1), (range (2^a+1)).sup' hs c, ?_⟩
  intro y
  rw [axisMax, Finset.sup'_apply]
  obtain ⟨n,hn,he⟩ := exists_mem_eq_sup' hs (fun n => F n y)
  rw [he]
  exact (hc n y).trans (le_sup' c hn)

theorem good_sqMax (h : ∀ n, Good (F n)) (a : ℕ) : Good (sqMax a F) :=
  good_axisMax (fun n => good_sq (h n)) a

theorem good_gridMax (h : ∀ n p, Good (D n p)) (a b : ℕ) : Good (gridMax a b D) :=
  good_axisMax (fun p => good_sqMax (fun n => h n p) a) b

/-- A block sum with a constant factor can be averaged term by term. -/
theorem avg_bound_of_nested_sum {G : ℕ → ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : Good f) (hG : ∀ i k, Good (G i k)) (c : ℝ) (a : ℕ)
    (h : ∀ y, f y ≤ c * ∑ i ∈ range (a+1), ∑ k ∈ range (2^(a-i)), G i k y) :
    avg f ≤ c * ∑ i ∈ range (a+1), ∑ k ∈ range (2^(a-i)), avg (G i k) := by
  have hg (i : ℕ) : Good (fun y => ∑ k ∈ range (2^(a-i)), G i k y) :=
    good_sum fun k _ => hG i k
  have hgg : Good (fun y => ∑ i ∈ range (a+1), ∑ k ∈ range (2^(a-i)), G i k y) :=
    good_sum fun i _ => hg i
  apply (avg_mono hf ((good_const c).mul hgg) h).trans_eq
  rw [avg_mul, avg_sum (fun i _ => hg i)]
  exact congrArg (c * ·) (sum_congr rfl fun i _ => avg_sum fun k _ => hG i k)

/-- One-axis maximal inequality with explicit integrated block sums. -/
theorem avg_sqMax (hF : ∀ n, Good (F n)) (h0 : ∀ y, F 0 y = 0) (a : ℕ) :
    avg (sqMax a F) ≤ (a+1 : ℝ) * ∑ i ∈ range (a+1),
      ∑ k ∈ range (2^(a-i)), avg (fun y => (inc F i k y)^2) := by
  refine avg_bound_of_nested_sum (good_sqMax hF a)
    (G := fun i k y => (inc F i k y)^2)
    (fun i k => good_sq ((hF _).sub (hF _))) _ _ ?_
  exact fun y => axisMax_le fun _ hn => prefix_sq h0 hn y

/-- A uniform estimate at each scale loses at most the square of the number of scales. -/
theorem avg_sqMax_le (hF : ∀ n, Good (F n)) (h0 : ∀ y, F 0 y = 0) {B : ℝ}
    (hB : ∀ i ≤ a, ∑ k ∈ range (2^(a-i)), avg (fun y => (inc F i k y)^2) ≤ B) :
    avg (sqMax a F) ≤ (a+1 : ℝ)^2 * B := by
  apply (avg_sqMax hF h0 a).trans
  calc
    _ ≤ (a+1 : ℝ) * ∑ _i ∈ range (a+1), B :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum fun i hi => hB i (Nat.le_of_lt_succ (mem_range.mp hi))) (by positivity)
    _ = _ := by simp [sq, mul_assoc]

end BeyondBox.DyadicMax
