module

public import BeyondBox.Endpoint.Scales

/-!
# An empty annulus when the cubic error is bounded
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

theorem ideal (ht : 0 < t) (h : t*r.den ≤ N)
    (hw : |α-(r:ℝ)| * (N:ℝ)^3 ≤ t/4)
    (hv : v ≤ N^2) (hp : near_zero α (t/2) N v) :
    near_zero α (t/4) N v := by
  obtain ⟨z,hz⟩ := hp
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hn := (mul_pos ht hd).trans_le h
  have hi : |(α-(r:ℝ))*v| ≤ t/4/N := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) v)]
    refine (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hv : (v:ℝ) ≤ (N:ℝ)^2) (abs_nonneg _)).trans ?_
    rw [le_div_iff₀ hn]
    linarith only [hw]
  have he : |(r:ℝ)*v-z| ≤ t/2/N+t/4/N := by
    rw [show (r:ℝ)*v-z=α*v-z-(α-(r:ℝ))*v by ring]
    exact (abs_sub _ _).trans (add_le_add hz hi)
  have hu : |(r:ℝ)*v-z| * r.den < 1 := by
    refine (mul_le_mul_of_nonneg_right he hd.le).trans_lt ?_
    rw [← add_div,div_mul_eq_mul_div,div_lt_iff₀ hn]
    nlinarith
  have hb : (r:ℝ)*v-z = 0 := by
    by_contra hne
    have hm := mul_ne_zero hne hd.ne'
    have eq : ((r:ℝ)*v-z)*r.den = ((r.num*v-z*r.den:ℤ):ℝ) := by
      rw [Rat.cast_def]; push_cast; field_simp
    rw [eq] at hm
    have hu' := Int.one_le_abs (show r.num*v-z*r.den ≠ 0 by exact_mod_cast hm)
    rw [← abs_of_pos hd,← abs_mul,eq] at hu
    exact hu.not_ge (by exact_mod_cast hu')
  exact ⟨z,by rwa [show α*v-z=(α-(r:ℝ))*v by linarith]⟩

theorem equal_counts (ht : 0 < t) (h : t*r.den ≤ N)
    (hw : |α-(r:ℝ)| * (N:ℝ)^3 ≤ t/4) :
    statistic α (t/2) N = statistic α (t/4) N := by
  have he : pairs (near_zero α (t/2) N) N = pairs (near_zero α (t/4) N) N := by
    ext ⟨i,j⟩
    rw [mem_pairs,mem_pairs]
    constructor
    · rintro ⟨hi,hj,hn,hp⟩
      exact ⟨hi,hj,hn,ideal ht h hw ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left hn 2)) hp⟩
    rintro ⟨hi,hj,hn,z,hz⟩
    exact ⟨hi,hj,hn,z,hz.trans (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))⟩
  rw [statistic,statistic,he]

end Endpoint

end BeyondBox.Pairs
