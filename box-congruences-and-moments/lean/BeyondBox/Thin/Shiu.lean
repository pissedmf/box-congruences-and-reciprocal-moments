module

public import BeyondBox.Thin.Divisors

/-!
# The ordinary-integer upper mean of Shiu

Use the uniform submultiplicative form for modulus one recorded in the
introduction of Nair and Tenenbaum, Short sums of certain arithmetic
functions. The two normalizations differ by Mertens' estimate.
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

open BeyondBox.Pairs.Dilation (sample tile)
open scoped Topology

variable {c u F Z Y q : ℝ} {S T E M : Finset ℕ} {w m d : ℕ}
  {L : Finset (ℕ × ℕ)}

variable {i' j' : ℕ}

def primesTo (Y : ℝ) := (segmentN ⌊Y⌋₊).filter Nat.Prime

structure Weight (f : ℕ → ℝ) : Prop where
  one : f 1 = 1
  range : ∀ n, 0 < n → 0 ≤ f n ∧ f n ≤ n.divisors.card
  sub : ∀ i j, 0 < i → 0 < j → i.Coprime j → f (i*j) ≤ f i * f j

def Average (K : ℝ) :=
  ∀ Y : ℝ, 2 ≤ Y → ∀ f, Weight f → ∀ a : ℝ, a = 1 ∨ a = 2 →
    ∑ n ∈ segmentN ⌊Y⌋₊, f n ≤ K * Y * (if a = 1 then 1 else log Y) *
      exp (∑ p ∈ primesTo Y, (f p-a)*(p:ℝ)⁻¹)

def Shiu : Prop := ∃ K : ℝ, 1 ≤ K ∧ Average K

def mark (S : Finset ℕ) (n : ℕ) := if n ∈ S then (1:ℝ) else 0

theorem marked (hs : S ⊆ primesTo Y) : ∑ p ∈ primesTo Y, mark S p * (p:ℝ)⁻¹ = mass S := by
  have he : (primesTo Y).filter (· ∈ S) = S := by
    ext p
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun h => hs h)
  unfold mark
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,he,mass]

def siftWeight (S : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  if present S n then 0 else f n

theorem siftWeight_ok (hs : ∀ p ∈ S, Nat.Prime p) {f : ℕ → ℝ} (h : Weight f) :
    Weight (siftWeight S f) := by
  refine ⟨by simp [siftWeight,absent_one hs,h.one],?_,?_⟩
  · intro n hn
    unfold siftWeight
    split
    · exact ⟨le_rfl,by positivity⟩
    exact h.range n hn
  intro i j hi hj hg
  by_cases ha : present S (i*j)
  · rw [siftWeight,ite_eq_left ha]
    apply mul_nonneg
    · exact ite_nonneg le_rfl (h.range _ hi).1
    exact ite_nonneg le_rfl (h.range _ hj).1
  simpa only [siftWeight,ite_eq_right ha,ite_eq_right (inherit_absence ha (dvd_mul_left j i)),
    ite_eq_right (inherit_absence ha (dvd_mul_right i j))] using h.sub i j hi hj hg

theorem primesOf (hs : S ⊆ primesTo Y) : ∀ p ∈ S, Nat.Prime p :=
  fun _ hp => (mem_filter.mp (hs hp)).2

theorem Average.sift (h : Average K) (hk : 0 < K) (hy : 2 ≤ Y)
    (hs : S ⊆ primesTo Y) (ht : T ⊆ primesTo Y)
    {f : ℕ → ℝ} (hf : Weight f) {a z : ℝ} (ha : a = 1 ∨ a = 2)
    (hp : ∀ p : ℕ, Nat.Prime p → siftWeight S f p ≤ a - mark S p - z*mark T p) :
    ∑ n ∈ segmentN ⌊Y⌋₊, siftWeight S f n ≤
      K*Y*(if a = 1 then 1 else log Y)*exp (-mass S - z*mass T) := by
  have hj : 0 ≤ log Y := log_nonneg (by linarith)
  have hh : 0 < Y := by linarith
  refine (h _ hy _ (siftWeight_ok (primesOf hs) hf) _ ha).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by split <;> positivity))
  rw [← marked hs,← marked ht,mul_sum,← sum_neg_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro p h'
  linarith only [mul_le_mul_of_nonneg_right (hp p (mem_filter.mp h').2)
    (by positivity : 0 ≤ (p:ℝ)⁻¹)]

end Thin

end BeyondBox.Pairs
