module

public import BeyondBox.Adaptive.Squares

/-!
# The repeated-prime error after the divisor cutoff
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

open PrimeSum Buckets
open scoped ContDiff

def squareError (C J : ℝ) := C*(20000*J+1)*exp (-80*J)

namespace Slice

variable (l : Slice ε J)

theorem reject (mt : Mertens) (hj : 1 ≤ J) (he : 0 < ε) (he' : ε ≤ 1)
    (hc : 0 ≤ C) (hx : 0 ≤ X) (hh : 0 < H) (hm : Distributed C X H J ε M)
    (hl : ∀ x ∈ L, x.1*x.2 ∈ M ∧ ((x.1*x.2).divisors.card:ℝ) ≤ exp (20*J)
      ∧ ¬l.clean (x.1*x.2) ∧ x.1 > 0 ∧ x.2 > 0) :
    (L.card:ℝ) ≤ (X/H)*squareError C J := by
  let f (x : Pair) := x.1*x.2
  have ha (x) (hx : x ∈ L) : f x ∈ l.repeaters M :=
    mem_filter.mpr ⟨(hl x hx).1,(hl x hx).2.2.1⟩
  have h₀ (w) (_ : w ∈ l.repeaters M) : ((L.filter fun x => f x = w).card:ℝ) ≤
      exp (20*J) := by
    rcases (L.filter fun x => f x = w).eq_empty_or_nonempty with hz|⟨x,hx⟩
    · rw [hz,card_empty,Nat.cast_zero]; exact (exp_pos _).le
    have hb : (w.divisors.card:ℝ) ≤ exp (20*J) := by
      rw [← (mem_filter.mp hx).2]; exact (hl _ (mem_filter.mp hx).1).2.1
    refine le_trans ?_ hb
    rw [Nat.cast_le]
    apply card_le_card_of_injOn Prod.fst
    · intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      obtain ⟨h₁,h₂⟩ := (hl _ hy).2.2.2
      rw [← he]
      exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos h₁ h₂).ne'⟩
    intro y hy z hz hi
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    have hv := he.trans (mem_filter.mp hz).2.symm
    unfold f at hv
    rw [← hi] at hv
    exact Prod.ext hi (Nat.eq_of_mul_eq_mul_left (hl _ hy).2.2.2.1 hv)
  have hs := sum_fiberwise_of_maps_to ha (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hs
  have hh' := sum_le_sum h₀
  rw [hs,sum_const,nsmul_eq_mul] at hh'
  refine hh'.trans ((mul_le_mul_of_nonneg_right (l.repeated mt hj he he' hc hx hh hm)
    (exp_pos _).le).trans_eq ?_)
  rw [squareError,mul_assoc _ (exp _) _,← exp_add,show -(100*J)+20*J = -80*J by ring]
  ring

end Slice

end Thin

end BeyondBox.Pairs
