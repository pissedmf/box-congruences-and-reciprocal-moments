module

public import BeyondBox.ModularMoment.Multiples

/-!
# The exact mean of the local gcd factors
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.ModularMoment.Pair

open Hyperbola
open scoped Topology

open Arc Endpoint
open Size hiding row

variable {R N X Y u L : ℝ} {q H : ℕ}

theorem gcd_mean (hq : 0 < q) (u : ℝ) (hL : 0 ≤ L) :
    |(∑ c ∈ integers u (u+L), G q c) - L| ≤ g q := by
  have he : ∑ i ∈ segmentN q, row q i * (L/(q.gcd i)) = L := by
    have hh (i : ℕ) : row q i * (L/(q.gcd i)) = L/q := by
      have hi := Nat.gcd_pos_of_pos_left i hq
      unfold row
      field_simp
    simp only [hh, sum_const, segment_card, nsmul_eq_mul]
    field_simp
  have ht : (∑ c ∈ integers u (u+L), G q c) - L =
      ∑ i ∈ segmentN q, row q i *
        (((multiples (q.gcd i) u L).card:ℝ) - L/(q.gcd i)) := by
    simp only [G,mul_sub,sum_sub_distrib,he]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [ht, ← full_mass hq]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (row_nn _ _)]
  exact mul_le_of_le_one_right (row_nn _ _)
    (multiples_bound (Nat.gcd_pos_of_pos_left _ hq) u hL)

theorem Supply.mean (s : Supply R N q H) (u : ℝ) (hL : 0 ≤ L)
    (hx : 0 ≤ X) (hX : X ≤ R*N) (hy : 0 ≤ Y) (hY : Y ≤ R*N) :
    |(∑ c ∈ integers u (u+L), expected q c X Y) - X*Y/q*L| ≤ N/R^5 := by
  have hn := zero_lt_one.trans_le s.site
  have hr := zero_lt_one.trans_le s.large
  have hp := s.pos
  have hg := (gcd_mean s.pos u hL).trans ((gle q).trans (s.divisors (dvd_refl _)))
  unfold expected
  rw [← mul_sum,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ X*Y/q)]
  refine (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul hX hY hy
    (by positivity)) (Nat.cast_nonneg _)) hg (abs_nonneg _) (by positivity)).trans ?_
  have hl := s.lower
  field_simp
  linarith only [hl]

end BeyondBox.ModularMoment.Pair
