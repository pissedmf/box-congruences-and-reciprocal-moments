module

public import BeyondBox.Endpoint.Central

/-!
# A lower bound for the mass of divisors whose complements are also short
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

theorem middle_mass (h : (q:ℝ) ≤ K*g q*M) (hc : 4*((small q K).card:ℝ) ≤ g q) :
    g q / 2 ≤ ∑ d ∈ middle q M, weight d := by
  have hu := (card_le_card (small_cover h)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hu
  rw [Nat.cast_add] at ht
  have he := sum_le_card_nsmul (q.divisors \ middle q M) weight 1
    (fun _ he => wle (Nat.pos_of_mem_divisors (mem_sdiff.mp he).1))
  rw [nsmul_eq_mul,mul_one] at he
  have hh : middle q M ⊆ q.divisors := filter_subset _ _
  have hi := sum_sdiff hh (f:=weight)
  unfold g at *
  linarith only [hi,he,ht,hc]

theorem lower_div (h : d ≤ M) (hd : 0 < d) :
    (M:ℝ) ≤ 2 * ((M/d:ℕ):ℝ) * d := by
  have hp : 1 ≤ M/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
  have h' := Nat.lt_div_mul_add hd (a:=M)
  have hh : d ≤ M/d*d := le_mul_of_one_le_left (Nat.zero_le _) hp
  exact_mod_cast (show M ≤ 2*(M/d)*d by nlinarith)

theorem lower_ratio (h : d ≤ M) (hd : 0 < d) :
    (M:ℝ) / d ≤ 2 * ((M/d:ℕ):ℝ) :=
  (div_le_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).mpr (lower_div h hd)

end Endpoint

end BeyondBox.Pairs
