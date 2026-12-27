module

public import BeyondBox.ModularMoment.Term
public import BeyondBox.Hyperbola.Mass

/-!
# The exact gcd model for residues of small content
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.ModularMoment.Pair

open Hyperbola
open scoped Topology

variable {R N X Y : ℝ} {q H : ℕ} {a c : ℤ}

/-- The complete-period main term. Its average will be taken by
interchanging the residue and gcd sums. -/
def expected (q : ℕ) (c : ℤ) (X Y : ℝ) := X*Y/q * G q c

theorem Supply.good (s : Supply R N q H) (ha : IsCoprime a (q:ℤ))
    (hs : (common c q:ℝ) ≤ R^8)
    (hx : 0 ≤ X) (hX : X ≤ R*N) (hy : 0 ≤ Y) (hY : Y ≤ R*N) :
    |Hyperbola.count a c q 0 X 0 Y - expected q c X Y| ≤
      14/R^8*N^2/q := by
  have hq := s.pos
  have hr := zero_lt_one.trans_le s.large
  have hp : 0 ≤ (q:ℝ) := Nat.cast_nonneg _
  have hm : expected q c X Y = X*Y/q^2 * Hyperbola.count a c q 0 q 0 q := by
    rw [expected, ← full hq ha]
    ring
  rw [hm,transform (h:=c) rfl hq ha le_rfl hx le_rfl hy,
    transform (h:=c) rfl hq ha le_rfl hp le_rfl hp]
  simp only [mul_sum,← sum_sub_distrib,zero_div]
  rw [show 14/R^8*N^2/q = R*(R*(14/R^10*N^2/q)) by field_simp]
  apply finite_error _ _ (by positivity) (s.divisors (right_dvd c q))
  intro j hj
  have hd := Nat.dvd_of_mem_divisors hj
  have hv := (Nat.div_dvd_of_dvd hd).trans (right_dvd c q)
  apply finite_error _ _ (by positivity) (s.divisors hv)
  intro b hb
  rw [mul_left_comm _ (mu b), ← mul_sub, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (mu_le b)).trans ?_
  exact s.term (right_dvd c q) hs (a*b) (reduced_unit hq rfl)
    (mul_pos (Nat.pos_of_mem_divisors hj) (Nat.pos_of_mem_divisors hb))
    (quotient_pos (common_pos c hq) hd) hx hX hy hY

end BeyondBox.ModularMoment.Pair
