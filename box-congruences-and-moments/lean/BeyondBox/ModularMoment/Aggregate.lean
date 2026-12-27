module

public import BeyondBox.ModularMoment.Mean

/-!
# Summing all residue classes with a power saving
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.ModularMoment.Pair

open Hyperbola
open scoped Topology

open Arc

variable {R N X Y L : ℝ} {q H : ℕ} {a : ℤ}

theorem Supply.aggregate (s : Supply R N q H) (ha : IsCoprime a (q:ℤ))
    (u : ℝ) (hL : 0 ≤ L) (hl : L ≤ R*q/N)
    (hx : 0 ≤ X) (hX : X ≤ R*N) (hy : 0 ≤ Y) (hY : Y ≤ R*N) :
    |(∑ c ∈ integers u (u+L), Hyperbola.count a c q 0 X 0 Y) - X*Y/q*L| ≤
      33*N/R^3 := by
  let S := integers u (u+L)
  let P (c : ℤ) := (common c q:ℝ) ≤ R^8
  let f (c : ℤ) := Hyperbola.count a c q 0 X 0 Y - expected q c X Y
  have hn := zero_lt_one.trans_le s.site
  have hr := zero_lt_one.trans_le s.large
  have hp := s.pos
  have hg : |∑ c ∈ S.filter P, f c| ≤ 28*N/R^3 := by
    have hc : ((S.filter P).card:ℝ) ≤ 2*R*q/N :=
      (Nat.cast_le.mpr (card_filter_le _ _)).trans (band_size s u hL hl)
    refine (finite_error _ _ (by positivity : 0 ≤ 14/R^8*N^2/q) hc
      (fun c h => s.good ha (mem_filter.mp h).2 hx hX hy hY)).trans ?_
    calc
      _ = 28*N/R^7 := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ s.large (by decide))
  have hb : |∑ c ∈ S.filter (fun c => ¬ P c), f c| ≤ 4*N/R^3 := by
    refine (finite_error _ _ (by positivity : 0 ≤ 2*R^3*N^2/q)
      (sparse_band s u hL hl) (fun c _ => s.bad ha c hx hX hy hY)).trans_eq ?_
    field_simp
    ring
  have hm := (s.mean u hL hx hX hy hY).trans
    (div_le_div_of_nonneg_left hn.le (by positivity)
      (pow_le_pow_right₀ s.large (by decide : 3 ≤ (5:ℕ))))
  have he : |∑ c ∈ S, f c| ≤ 28*N/R^3 + 4*N/R^3 := by
    rw [← sum_filter_add_sum_filter_not S P f]
    exact (abs_add_le _ _).trans (add_le_add hg hb)
  unfold f S at he
  rw [sum_sub_distrib] at he
  exact (abs_sub_le _ _ _).trans ((add_le_add he hm).trans_eq (by ring))

end BeyondBox.ModularMoment.Pair
