module

public import BeyondBox.Thin.Shiu

/-!
# Two submultiplicative weights for exceptional coordinates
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

theorem tau_ok (h : ∀ p ∈ E, Nat.Prime p) : Weight (tau E) :=
  ⟨tau_one h,fun _ _ => ⟨tau_nn _ _,tau_le _ _⟩,fun i j _ _ _ => tau_mul E i j⟩

theorem Average.tau_bound (h : Average K) (hk : 0 < K) (hy : 2 ≤ Y)
    (hs : S ⊆ primesTo Y) (ht : T ⊆ primesTo Y) :
    ∑ n ∈ segmentN ⌊Y⌋₊, siftWeight S (tau T) n ≤
      K*Y*log Y*exp (-mass S - mass T) := by
  have hp (p : ℕ) (h' : p.Prime) :
      siftWeight S (tau T) p ≤ 2 - mark S p - 1*mark T p := by
    have he : present S p ↔ p ∈ S := by
      refine ⟨?_,fun he => ⟨p,he,dvd_refl _⟩⟩
      rintro ⟨q,hq,hd⟩
      rwa [← (Nat.prime_dvd_prime_iff_eq (primesOf hs q hq) h').mp hd]
    rw [siftWeight,tau_prime (primesOf ht) h']
    by_cases hi : p ∈ S <;> by_cases hj : p ∈ T <;> norm_num [mark,he,hi,hj]
  simpa using h.sift hk hy hs ht (tau_ok (primesOf ht)) (Or.inr rfl) hp

def rare (T : Finset ℕ) (n : ℕ) := exp (-(1/4000)*distinct T n)

theorem rare_ok (T : Finset ℕ) : Weight (rare T) := by
  refine ⟨by simp [rare,distinct],fun n hn => ⟨(exp_pos _).le,?_⟩,?_⟩
  · refine le_trans (b:=1) (exp_le_one_iff.mpr ?_) ?_
    · unfold distinct
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)
    exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn.ne'⟩)
  intro i j hi hj hg
  have hd : Disjoint (T ∩ i.primeFactors) (T ∩ j.primeFactors) :=
    hg.disjoint_primeFactors.mono inter_subset_right inter_subset_right
  rw [rare,rare,rare,distinct,Nat.primeFactors_mul hi.ne' hj.ne',inter_union_distrib_left,
    card_union_of_disjoint hd,Nat.cast_add,mul_add,exp_add]
  exact le_rfl

theorem Average.rare_bound (h : Average K) (hk : 0 < K) (hy : 2 ≤ Y)
    (hs : S ⊆ primesTo Y) (ht : T ⊆ primesTo Y) (hd : Disjoint S T) :
    ∑ n ∈ segmentN ⌊Y⌋₊, siftWeight S (rare T) n ≤
      K*Y*exp (-mass S - (1/4001)*mass T) := by
  have hp (p : ℕ) (h' : p.Prime) :
      siftWeight S (rare T) p ≤ 1 - mark S p - (1/4001)*mark T p := by
    by_cases hi : p ∈ S
    · have he : present S p := ⟨p,hi,dvd_refl _⟩
      have hj : p ∉ T := disjoint_left.mp hd hi
      simp [siftWeight,mark,he,hi,hj]
    refine le_trans (b:=rare T p) (by unfold siftWeight; split; exact (exp_pos _).le; exact le_rfl) ?_
    by_cases hj : p ∈ T
    · have he : T ∩ p.primeFactors = {p} := by rw [h'.primeFactors]; simp [hj]
      rw [rare,distinct,he,card_singleton,Nat.cast_one,mul_one,exp_neg,inv_eq_one_div]
      unfold mark
      rw [ite_eq_right hi,ite_eq_left hj]
      refine (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/4000+1)
        (add_one_le_exp _)).trans (by norm_num)
    have he : T ∩ p.primeFactors = ∅ := by rw [h'.primeFactors]; simp [hj]
    simp [rare,distinct,he,mark,hi,hj]
  simpa using h.sift hk hy hs ht (rare_ok T) (Or.inl rfl) hp

end Thin

end BeyondBox.Pairs
