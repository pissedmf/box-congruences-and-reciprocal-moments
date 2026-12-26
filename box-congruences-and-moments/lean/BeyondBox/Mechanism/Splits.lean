module

public import BeyondBox.Mechanism.Differences

/-!
# A split of the modulus bounds every extension of a pair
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

def roots (N q i : ℕ) := (segmentN N).filter (same q i)

def piece (N i d e : ℕ) :=
  (segmentN N).filter fun j => i ≡ j [MOD d] ∧ 0 ≡ j+i [MOD e]

theorem split_modulus (h : same q i j) :
    ∃ d e : ℕ, d*e = q ∧ i ≡ j [MOD d] ∧ 0 ≡ j+i [MOD e] := by
  have he : (q:ℤ) ∣ ((j:ℤ)-i)*(j+i) := by
    have hv := Nat.modEq_iff_dvd.mp h
    push_cast at hv
    rwa [show ((j:ℤ)-i)*(j+i)=(j:ℤ)^2-i^2 by ring]
  obtain ⟨a,b,ha,hb,hc⟩ := Int.dvd_mul.mp he
  refine ⟨a.natAbs,b.natAbs,?_,Nat.modEq_iff_dvd.mpr ?_,Nat.modEq_iff_dvd.mpr ?_⟩
  · rw [← Int.natAbs_mul,hc,Int.natAbs_natCast]
  · rw [Int.natCast_natAbs,abs_dvd]
    exact ha
  rw [Int.natCast_natAbs,abs_dvd,Nat.cast_add,Nat.cast_zero,sub_zero]
  exact hb

theorem cover (N i : ℕ) (hq : 0 < q) :
    roots N q i ⊆ q.divisors.biUnion (fun d => piece N i d (q/d)) := by
  intro j hj
  obtain ⟨hj',he⟩ := mem_filter.mp hj
  obtain ⟨d,e,hd,ha,hb⟩ := split_modulus he
  subst q
  refine mem_biUnion.mpr ⟨d,Nat.mem_divisors.mpr ⟨dvd_mul_right ..,hq.ne'⟩,?_⟩
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_mul_pos_right hq)]
  exact mem_filter.mpr ⟨hj',ha,hb⟩

theorem step_size (hj : j ∈ piece N i d e) (hk : k ∈ piece N i d e) (hh : j < k) :
    d.lcm e ≤ k-j := by
  obtain ⟨_,ha,hb⟩ := mem_filter.mp hj
  obtain ⟨_,hc,hd⟩ := mem_filter.mp hk
  have he : j ≡ k [MOD e] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl i) (hb.symm.trans hd)
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hh) (Nat.lcm_dvd
    ((Nat.modEq_iff_dvd' hh.le).mp (ha.symm.trans hc)) ((Nat.modEq_iff_dvd' hh.le).mp he))

theorem piece_cost (hd : 0 < d) (he : 0 < e) (N i : ℕ) :
    ((piece N i d e).card:ℝ) ≤ 2*(N:ℝ)/(d.lcm e) + 3 := by
  let l : ℝ := d.lcm e
  have hp : 0 < l := by unfold l; exact_mod_cast Nat.lcm_pos hd he
  rw [mul_div_assoc]
  refine Primitive.separated (fun j => (j:ℝ)/l) (by positivity) ?_ ?_
  · intro j hj
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (seg.mp (mem_filter.mp hj).1).2) hp.le
  intro j hj k hk hn
  rw [← sub_div,abs_div,abs_of_pos hp,le_div_iff₀ hp,one_mul]
  rcases lt_or_gt_of_ne hn with h | h
  · rw [abs_sub_comm,abs_of_nonneg (by exact sub_nonneg.mpr (Nat.cast_le.mpr h.le) : 0 ≤ (k:ℝ)-j)]
    have := Nat.cast_le (α:=ℝ) |>.mpr (step_size hj hk h)
    rwa [Nat.cast_sub h.le] at this
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.le))]
  have := Nat.cast_le (α:=ℝ) |>.mpr (step_size hk hj h)
  rwa [Nat.cast_sub h.le] at this

end Multiplicity

end BeyondBox.Pairs
