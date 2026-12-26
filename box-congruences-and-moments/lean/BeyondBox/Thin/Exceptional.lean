module

public import BeyondBox.Thin.Weights

/-!
# Exponential tails with simultaneous avoidance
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

theorem threshold {f : ℕ → ℝ} (hf : Weight f) (hs : E ⊆ segmentN ⌊Y⌋₊)
    (h : ∀ n ∈ E, ¬ present S n ∧ Z ≤ f n) :
    (E.card:ℝ)*Z ≤ ∑ n ∈ segmentN ⌊Y⌋₊, siftWeight S f n := by
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg hs ?_)
  · intro n hn
    rw [siftWeight,ite_eq_right (h n hn).1]
    exact (h _ hn).2
  intro n hn _
  exact ite_nonneg le_rfl (hf.range _ (mem_Icc.mp hn).1).1

def decay (q : ℝ) := exp (-q/100000000)

theorem Average.few (h : Average K) (hk : 0 < K) (hy : 2 ≤ Y)
    (hs : S ⊆ primesTo Y) (ht : T ⊆ primesTo Y) (hd : Disjoint S T)
    (hq : 0 ≤ q) (hm : q-2 ≤ mass T)
    (he : E ⊆ segmentN ⌊Y⌋₊)
    (hb : ∀ n ∈ E, ¬ present S n ∧ distinct T n < 0.9995*q) :
    (E.card:ℝ) ≤ Y * (K * exp 1 * decay q * exp (-mass S)) := by
  have hp : 0 < Y := by linarith
  have hh := threshold (S:=S) (Z:=exp (-(1/4000)*(0.9995*q))) (rare_ok T) he (by
    intro n hn
    exact ⟨(hb _ hn).1,exp_le_exp.mpr (by linarith [(hb _ hn).2])⟩)
  rw [← le_div_iff₀ (exp_pos _)] at hh
  refine hh.trans ((div_le_div_of_nonneg_right (h.rare_bound hk hy hs ht hd)
    (exp_pos _).le).trans ?_)
  rw [mul_div_assoc,← exp_sub,decay,mul_assoc K (exp 1),← exp_add,mul_assoc K (exp _),← exp_add,
    ← mul_assoc Y,mul_comm Y K]
  gcongr
  linarith

theorem Average.many (h : Average K) (hk : 0 < K) (hy : 2 ≤ Y)
    (hs : S ⊆ primesTo Y) (ht : T ⊆ primesTo Y)
    (he : E ⊆ segmentN ⌊Y⌋₊)
    (hb : ∀ n ∈ E, ¬ present S n ∧ exp q/2 ≤ tau T n) :
    (E.card:ℝ) ≤ Y * (2*K*log Y*exp (-mass T-q) * exp (-mass S)) := by
  have hp : 0 < Y := by linarith
  have hh := threshold (tau_ok (primesOf ht)) he hb
  rw [← le_div_iff₀ (by positivity)] at hh
  refine hh.trans ((div_le_div_of_nonneg_right (h.tau_bound hk hy hs ht)
    (by positivity)).trans_eq ?_)
  rw [exp_sub,exp_sub,exp_neg,exp_neg]
  field_simp

end Thin

end BeyondBox.Pairs
