module

public import BeyondBox.Mechanism.Splits

/-!
# A square divisor controls the size of each fiber
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Multiplicity

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

open Spectrum Correlation

variable {d e w g q v G : ℕ} {B A : ℝ}

def Largest (q g : ℕ) := 0 < g ∧ g^2 ∣ q ∧ ∀ d : ℕ, d^2 ∣ q → d ≤ g

theorem largest (hq : 0 < q) : ∃ g, Largest q g := by
  let A := q.divisors.filter fun d => d^2 ∣ q
  have h1 : 1 ∈ A := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hq.ne'⟩,by simp⟩
  have hh : A.Nonempty := ⟨_,h1⟩
  refine ⟨A.max' hh,le_max' _ 1 h1,(mem_filter.mp (max'_mem A hh)).2,fun d hd =>
    le_max' A d (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hq.ne'⟩,hd⟩)⟩
  exact dvd_trans (dvd_pow_self d (by decide : 2 ≠ 0)) hd

theorem split_cost (hq : 0 < q) (hg : Largest q g) (hd : d ∈ q.divisors) (N i : ℕ) :
    ((piece N i d (q/d)).card:ℝ) ≤ 2*N*g/(q:ℝ)+3 := by
  have hv := (Nat.mem_divisors.mp hd).1
  have hp := Nat.pos_of_dvd_of_pos hv hq
  let e := q/d
  have he : 0 < e := Nat.div_pos (Nat.le_of_dvd hq hv) hp
  have hm : d*e = q := Nat.mul_div_cancel' hv
  have h₀ : d.gcd e ≤ g :=
    hg.2.2 _ (by rw [← hm,sq]; exact mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))
  have hi : (q:ℝ) ≤ (g:ℝ)*(d.lcm e) := by
    have hh : q ≤ g*d.lcm e :=
      ((Nat.gcd_mul_lcm d e).trans hm).symm.le.trans (Nat.mul_le_mul_right _ h₀)
    exact_mod_cast hh
  refine (piece_cost hp he N i).trans (add_le_add_left ?_ _)
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.lcm_pos hp he) (by positivity),mul_assoc _ (g:ℝ)]
  exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem roots_bound (hq : 0 < q) (hg : Largest q g) (N i : ℕ) :
    ((roots N q i).card:ℝ) ≤ divs q * (2*N*g/(q:ℝ)+3) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (cover N i hq)).trans card_biUnion_le)
  rw [Nat.cast_sum] at h
  refine h.trans ((sum_le_sum fun d hd => split_cost hq hg hd N i).trans ?_)
  rw [sum_const,nsmul_eq_mul,divs]

theorem small_modulus (h : (starts N q).Nonempty) : q ≤ N^2 := by
  obtain ⟨z,hz⟩ := h
  have he : (increasing N q).Nonempty := by
    rcases mem_union.mp (starts_cover N q hz) with h | h
    · exact ⟨z,h⟩
    obtain ⟨i,hi,_⟩ := mem_image.mp h
    exact ⟨i,hi⟩
  obtain ⟨i,hi⟩ := he
  obtain ⟨ha,hb⟩ := mem_filter.mp hi
  obtain ⟨hp,hl⟩ := seg.mp (gap_range ha)
  exact (Nat.le_of_dvd hp hb).trans hl

end Multiplicity

end BeyondBox.Pairs
