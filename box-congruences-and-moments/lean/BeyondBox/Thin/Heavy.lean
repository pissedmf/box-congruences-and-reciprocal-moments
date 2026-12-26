module

public import BeyondBox.Thin.Rare

/-!
# Allowing a prime on the unrestricted side of the class cutoff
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

variable (g : Setup C X J H ε K c u r M) (h : Sides C X J A B)
    (hC : C ≤ exp J) (hZ : Z ≤ stop ε J)
    (a : Average W) (hw : 1 ≤ W) (mt : Mertens)
include g h hC hZ a hw mt

theorem Setup.many (hY : ∀ P, 1 ≤ P → P ≤ exp Z → T ⊆ primesTo (A/P))
    (hq : 0 ≤ q) (hm : J-8*q ≤ mass T) :
    RareAfter A (start ε J) Z (loss W q) (fun n => exp (16*q) < tau T n) := by
  intro i hi E he hb
  let U := start ε J
  have hu : 0 < U := by unfold U; linarith [g.lo]
  have hh : 1 ≤ exp (U+i) := one_le_exp (by positivity)
  have hr := g.room_for h hC hh (exp_le_exp.mpr (hi.trans hZ))
  have hv : U ≤ U+i := le_add_of_nonneg_right (by positivity)
  have hs := segment_le (U:=U) ((exp_le_exp.mpr (hi.trans hZ)).trans hr.free)
  have hT := hY _ hh (exp_le_exp.mpr hi)
  have hp := zero_lt_one.trans_le hw
  have hl (n) (hn : n ∈ E) : ¬present (segment U (U+i)) n ∧ exp (16*q)/2 ≤ tau T n := by
    obtain ⟨ha,p,hp',hd⟩ := hb _ hn
    have ht : tau T p ≤ 2 := by
      rw [tau_prime (primesOf hT) (mem_segment.mp hp').1]
      split <;> norm_num
    exact ⟨ha,by linarith only [hd,tau_mul T n p,mul_le_mul_of_nonneg_left ht (tau_nn T n)]⟩
  have hy : 0 < A/exp (U+i) := by linarith [hr.big]
  have ht := log_nonneg (show 1 ≤ A/exp (U+i) by linarith [hr.big])
  refine (a.many hp hr.big hs hT he hl).trans (mul_le_mul_of_nonneg_left ?_ hy.le)
  have h₁ := mul_le_mul_of_nonneg_left hr.high (show 0 ≤ 2*W by positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le)
    (interval_ratio mt g.lo hv) (exp_pos _).le (by positivity)).trans ?_
  have h₂ : exp J * exp (-mass T-16*q) * exp 2 ≤ exp 3 * decay q := by
    rw [decay,← exp_add,← exp_add,← exp_add,exp_le_exp]; linarith
  have hh' := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 4*W*(U/(U+i)) by positivity)
  unfold loss ratio
  unfold U at hh' ⊢
  linarith only [hh']

omit hZ mt in
theorem Setup.high_divisors (he : E ⊆ segmentN ⌊A⌋₊)
    (hb : ∀ n ∈ E, exp (10*J) < (n.divisors.card:ℝ)) :
    (E.card:ℝ) ≤ A * (4*W*exp (-9*J)) := by
  have hy := g.room_original h hC
  have hp := zero_lt_one.trans_le hw
  have hl (n) (hn : n ∈ E) : ¬present ∅ n ∧ exp (10*J)/2 ≤ tau ∅ n := by
    rw [tau_empty]
    exact ⟨by simp [present],by linarith [hb n hn,Nat.cast_nonneg (α:=ℝ) n.divisors.card]⟩
  refine (a.many hp hy.big (empty_subset _) (empty_subset _) he hl).trans ?_
  simp only [mass,sum_empty,neg_zero,zero_sub,exp_zero,mul_one]
  have h₁ := mul_le_mul_of_nonneg_left hy.high (show 0 ≤ 2*W by positivity)
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h₁
    (exp_pos _).le).trans_eq ?_) (g.ap h).le
  rw [show -9*J = J + -(10*J) by ring,exp_add]
  ring

end Thin

end BeyondBox.Pairs
