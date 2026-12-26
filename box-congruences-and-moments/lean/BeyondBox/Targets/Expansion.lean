module

public import BeyondBox.Targets.Fibres

/-!
# Counting a block of targets with full multiplicities
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Thin
open scoped Topology

namespace Targets

variable {a z : ℤ} {q h i j k d m n u v : ℕ} {x y A B C X ε ρ η θ δ H : ℝ} {r : ℚ}

/-- Count `a*u*v ≡ z+t` with `1 ≤ t ≤ k`. Repeated target residues count separately. -/
def block (a z : ℤ) (q m n k : ℕ) : ℝ :=
  ∑ u ∈ segmentN m, ∑ v ∈ segmentN n,
    (((segmentN k).filter fun t : ℕ => a*u*v ≡ z+t [ZMOD (q:ℤ)]).card:ℝ)

variable [NeZero q]

def mode (q : ℕ) [NeZero q] (a z : ℤ) (m n k h : ℕ) :=
  char ((z:ZMod q)*(h:ZMod q)) * progression (h:ZMod q) k *
    ∑ u ∈ segmentN m, progression ((-a:ZMod q)*(h:ZMod q)*(u:ZMod q)) n

theorem trivial_mode (a z : ℤ) (m n k : ℕ) :
    mode q a z m n k 0 = (k:ℂ)*m*n := by simp [mode,segment_card,mul_assoc]

private theorem split_mode (a z : ℤ) (m n k h : ℕ) :
    mode q a z m n k h = ∑ u ∈ segmentN m, ∑ v ∈ segmentN n, ∑ t ∈ segmentN k,
      char (((((z+(t:ℤ))-a*u*v : ℤ):ZMod q))*(h:ZMod q)) := by
  simp only [mode,progression,mul_sum,sum_mul]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro t _
  rw [← addition,← addition]
  push_cast
  congr 1
  ring

theorem expansion (a z : ℤ) (m n k : ℕ) :
    ((q:ℂ)*↑(block a z q m n k) - (k:ℂ)*m*n) = ∑ h ∈ Ico 1 q, mode q a z m n k h := by
  rw [sum_Ico_eq_sub _ (NeZero.pos q),sum_range_one,trivial_mode]
  congr 1
  unfold block
  push_cast
  simp only [split_mode]
  rw [sum_comm (s := range q),mul_sum]
  apply sum_congr rfl
  intro u _
  rw [sum_comm (s := range q),mul_sum]
  apply sum_congr rfl
  intro v _
  rw [sum_comm,← sum_boole,mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [ortho,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.modEq_iff_dvd]
  split <;> simp

theorem completion (ha : IsCoprime a (q:ℤ)) (z : ℤ) (m n k : ℕ) :
    |(q:ℝ)*block a z q m n k - (k:ℝ)*m*n| ≤
      ((m:ℝ)/q+1) * ((n:ℝ)*q.divisors.card + q*height q) * (q*height q) := by
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  push_cast
  rw [expansion]
  refine (norm_sum_le _ _).trans ?_
  have hl : (0:ℝ) ≤ (m:ℝ)/q+1 := by positivity
  have ht (h) (hh : h ∈ Ico 1 q) :
      ‖mode q a z m n k h‖ ≤ ((m:ℝ)/q+1) *
        ((n:ℝ)*(q.gcd h*weight q h) + q*height q*weight q h) := by
    rw [mode,norm_mul,norm_mul,unit,one_mul,← Int.cast_neg]
    refine (mul_le_mul (geometric hh k) (bilinear ha.neg_left h m n)
      (norm_nonneg _) (weight_nonneg q h)).trans (le_of_eq ?_)
    ring
  refine (sum_le_sum ht).trans ?_
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    mul_assoc _ _ ((q:ℝ)*height q),add_mul _ _ ((q:ℝ)*height q),mul_assoc (n:ℝ)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (gcd_total (NeZero.pos q)) (by positivity))
    (mul_le_mul_of_nonneg_left (total q) (mul_nonneg (Nat.cast_nonneg q) (hp q)))) hl

end Targets

end BeyondBox.Pairs
