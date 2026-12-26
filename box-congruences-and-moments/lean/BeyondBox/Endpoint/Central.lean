module

public import BeyondBox.Endpoint.Moment

/-!
# The two ends of the divisor interval carry little weight
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Limit
open scoped Topology

namespace Endpoint

variable {α C H K s t ε X : ℝ} {m n p q M N u v d k : ℕ} {r : ℚ}

theorem small_bound (hc : 0 < K) (hg : 256*K^2*fixed ≤ g q) :
    4*((small q K).card:ℝ) ≤ g q := by
  have hp := gnn q
  have hh : (√(K*g q)*inverse q)^4 ≤ (g q/4)^4 := by
    rw [mul_pow,show (4:ℕ)=2*2 by rfl,pow_mul (√(K*g q)),sq_sqrt (by positivity)]
    refine (mul_le_mul_of_nonneg_left (global q) (sq_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hg (pow_nonneg hp 3)]
  have hi := rankin q K
  have hu := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 4
  have ht := le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0)
    (by positivity : 0 ≤ g q/4) (hu.trans hh)
  linarith

theorem tiny (h : 0 < K) (hh : 4*K ≤ 1) (q : ℕ) :
    4*((small q K).card:ℝ) ≤ g q := by
  have hi : small q K ⊆ segmentN ⌊K*g q⌋₊ := by
    intro d hd
    obtain ⟨hd,hu⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_floor hu⟩
  have he := card_le_card hi
  rw [segment_card] at he
  have hp := gnn q
  have ht := (Nat.cast_le.mpr he).trans (Nat.floor_le (by positivity))
  linarith [mul_le_mul_of_nonneg_right hh hp]

def middle (q M : ℕ) := q.divisors.filter fun d => d ≤ M ∧ q/d ≤ M

theorem small_cover (h : (q:ℝ) ≤ K*g q*M) :
    q.divisors \ middle q M ⊆ small q K ∪ (small q K).image (fun d => q/d) := by
  intro d hd
  obtain ⟨hd,hn⟩ := mem_sdiff.mp hd
  have hh := Nat.dvd_of_mem_divisors hd
  have hi := Nat.pos_of_mem_divisors hd
  have hp := Nat.div_pos (Nat.divisor_le hd) hi
  have hq : (q:ℝ) = d * ((q/d:ℕ):ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hh).symm
  rw [hq] at h
  by_cases he : (d:ℝ) ≤ K*g q
  · exact mem_union_left _ (mem_filter.mpr ⟨hd,he⟩)
  by_cases ht : ((q/d:ℕ):ℝ) ≤ K*g q
  · exact mem_union_right _ (mem_image.mpr ⟨q/d,mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hh,(Nat.mem_divisors.mp hd).2⟩,ht⟩,
      Nat.div_div_self hh (Nat.mem_divisors.mp hd).2⟩)
  exfalso
  apply hn
  refine mem_filter.mpr ⟨hd,?_⟩
  constructor
  · apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_of_mul_le_mul_right _ (by exact_mod_cast hp : (0:ℝ) < (q/d:ℕ))
    exact h.trans (by rw [mul_comm (M:ℝ)]; gcongr; exact (lt_of_not_ge ht).le)
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hi : (0:ℝ) < d)
  exact h.trans (mul_le_mul_of_nonneg_right (lt_of_not_ge he).le (Nat.cast_nonneg _))

end Endpoint

end BeyondBox.Pairs
