module

public import BeyondBox.Targets.Weights

/-!
# An elementary bound on the incomplete bilinear character sum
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

variable [NeZero q]

def fibres (q : ℕ) (a : ℤ) (h m j : ℕ) :=
  (segmentN m).filter (fun u => Hyperbola.congr a j q (h,u))

omit [NeZero q] in
private theorem sparse (hq : 0 < q) (ha : IsCoprime a (q:ℤ)) (h m j : ℕ) :
    ((fibres q a h m j).card:ℝ) ≤
      if q.gcd h ∣ j then ((m:ℝ)/q+1)*q.gcd h else 0 := by
  by_cases hj : q.gcd h ∣ j
  · rw [ite_eq_left hj]
    obtain ⟨w,hw⟩ := Hyperbola.witness ha (u := h) (h := (j:ℤ)) (by exact_mod_cast hj)
    have hd := Nat.gcd_pos_of_pos_left h hq
    have hl := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left q h)) hd
    have hs : fibres q a h m j ⊆ Hyperbola.track
        (q/q.gcd h*(q.gcd h*(m/q+1))) (q/q.gcd h) w := by
      intro u hu
      obtain ⟨hm,he⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨?_,(Hyperbola.period hq ha hw).mp he⟩
      rw [← mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_left q h),mul_add,mul_one,mul_comm q]
      have := mem_Icc.mp hm
      exact mem_Icc.mpr ⟨this.1,this.2.trans (Nat.lt_div_mul_add hq).le⟩
    have ht := card_le_card hs
    rw [Hyperbola.exact_period hl] at ht
    refine (Nat.cast_le.mpr ht).trans ?_
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm]
    exact mul_le_mul_of_nonneg_right (add_le_add_left Nat.cast_div_le _) (by positivity)
  rw [ite_eq_right hj]
  have he : fibres q a h m j = ∅ := eq_empty_of_forall_notMem fun u hu => hj
    (by exact_mod_cast Hyperbola.required (mem_filter.mp hu).2)
  simp [he]

theorem collect (a : ℤ) (h m n : ℕ) :
    ∑ u ∈ segmentN m, ‖progression ((a:ZMod q)*(h:ZMod q)*(u:ZMod q)) n‖ =
    ∑ j ∈ range q, ((fibres q a h m j).card:ℝ) * ‖progression (j:ZMod q) n‖ := by
  let g := fun u : ℕ => (a:ZMod q)*(h:ZMod q)*(u:ZMod q)
  rw [← sum_fiberwise_of_maps_to (t := range q) (g := fun u => (g u).val)
    (fun u _ => mem_range.mpr (g u).val_lt)]
  apply sum_congr rfl
  intro j hj
  have he : ((segmentN m).filter fun u => (g u).val = j) = fibres q a h m j := by
    apply filter_congr
    intro u _
    have ht : (g u).val = j ↔ (j:ZMod q) = g u := by
      constructor
      · intro h₁
        rw [← h₁,ZMod.natCast_zmod_val]
      intro h₁
      rw [← h₁,ZMod.val_natCast_of_lt (mem_range.mp hj)]
    rw [ht]
    change _ ↔ ((q:ℤ) ∣ a*h*u-(j:ℤ))
    rw [← Int.modEq_iff_dvd,← ZMod.intCast_eq_intCast_iff]
    push_cast
    rfl
  rw [← he,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun u hu => ?_
  rw [← (mem_filter.mp hu).2,ZMod.natCast_zmod_val]

theorem bilinear (ha : IsCoprime a (q:ℤ)) (h m n : ℕ) :
    ‖∑ u ∈ segmentN m, progression ((a:ZMod q)*(h:ZMod q)*(u:ZMod q)) n‖ ≤
      ((m:ℝ)/q+1)*((q.gcd h:ℝ)*n+q*height q) := by
  have hq := NeZero.pos q
  have hd := Nat.gcd_pos_of_pos_left h hq
  refine (norm_sum_le _ _).trans ?_
  rw [collect,← sum_range_add_sum_Ico _ (show 1 ≤ q from hq),sum_range_one,
    Nat.cast_zero,progression_zero,Complex.norm_natCast,mul_add]
  apply add_le_add
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using sparse hq ha h m 0) (by positivity)
  have ht := mul_le_mul_of_nonneg_left (step hd (Nat.gcd_dvd_left q h))
    (show (0:ℝ) ≤ (m:ℝ)/q+1 by positivity)
  rw [indices,sum_filter,mul_sum] at ht
  refine le_trans ?_ ht
  apply sum_le_sum
  intro j hj
  refine (mul_le_mul (sparse hq ha h m j) (geometric hj n) (norm_nonneg _) ?_).trans ?_
  · split <;> positivity
  split <;> simp [mul_assoc]

end Targets

end BeyondBox.Pairs
