module

public import BeyondBox.CommonFrequency.Strong
public import BeyondBox.CommonFrequency.Exceptional

/-!
# Exceptional multipliers for a fixed window and for the whole cover
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q H K r z : ℕ} {D B C : ℝ} [NeZero q]

omit [NeZero q] in
theorem absorb {n q : ℕ} (_hC : 0 ≤ C) (hB : C < B)
    (h : (n:ℝ)*B ≤ C*(n+Real.sqrt (q*(n:ℝ)))) :
    (n:ℝ) ≤ C^2*q/(B-C)^2 := by
  have hp := sub_pos.mpr hB
  rw [le_div_iff₀ (by positivity)]
  by_cases hn : n=0
  · rw [hn,Nat.cast_zero,zero_mul]
    positivity
  have h' : (n:ℝ)*(B-C) ≤ C*Real.sqrt (q*(n:ℝ)) := by linarith
  have h'' := pow_le_pow_left₀ (by positivity) h' 2
  rw [mul_pow C,Real.sq_sqrt (by positivity)] at h''
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  linarith only [h'']

theorem flagged_subset (hd : Loss q D) (hχ : CharBound q D) (hz : z=0 ∨ BoxBound q D)
    (hr : 0 < r) (hrK : r ≤ K) (hK : K ≤ H) (hH : H ≤ q) (hk : H*K ≤ q)
    (hscale : (H:ℝ)^2*K ≤ D*q*r^2) (hB : 1032*D^11 < B) :
    ((flagged q z H r K B).card:ℝ) ≤ (1032*D^11)^2*q/(B-1032*D^11)^2 := by
  let A := flagged q z H r K B
  have ha : Reduced q A := fun _ h => ⟨mem_range.mp (mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have hp (a : ℕ) : ∃ x : Choice, a ∈ A → x.valid H r K ∧ B < V q z a x := by
    by_cases h : a ∈ A
    · obtain ⟨x,hx⟩ := (mem_filter.mp h).2.2
      exact ⟨x,fun _ => hx⟩
    exact ⟨⟨0,0,0,0⟩,fun h' => (h h').elim⟩
  choose x hx using hp
  have hn := hd.nn
  refine absorb (by positivity) hB (le_trans ?_
    (subset_average hd hχ hz hr hrK hK hH hk hscale ha x (fun a h => (hx a h).1)))
  simpa only [sum_const,nsmul_eq_mul] using
    sum_le_sum (s := A) fun a h => (hx a h).2.le

def allFlagged (q : ℕ) [NeZero q] (H r K : ℕ) (B : ℝ) : Finset ℕ :=
  (range (q/H+1)).biUnion fun j => flagged q (H*j) (2*H) r K B

theorem allFlagged_size (hd : Loss q D) (hχ : CharBound q D) (hb : BoxBound q D)
    (hr : 0 < r) (hrK : r ≤ K) (hK : K ≤ 2*H) (hH : 2*H ≤ q) (hk : 2*H*K ≤ q)
    (hscale : ((2*H:ℕ):ℝ)^2*K ≤ D*q*r^2) (hB : 1032*D^11 < B) :
    ((allFlagged q H r K B).card:ℝ) ≤
      ((q:ℝ)/H+1)*((1032*D^11)^2*q/(B-1032*D^11)^2) := by
  have h (j : ℕ) (_hj : j ∈ range (q/H+1)) :=
    flagged_subset (z := H*j) hd hχ (.inr hb) hr hrK hK hH hk hscale hB
  unfold allFlagged
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (add_le_add_left Nat.cast_div_le _) (by positivity)

end BeyondBox.CommonFrequency
