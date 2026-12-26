module

public import BeyondBox.Sieve.Keep

/-!
# Discarding products with a repeated medium prime
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Sieve PrimeBins ArithmeticFunction
open scoped ContDiff

namespace Size

variable {q δ C : ℝ}

variable {w m u v : ℕ} {W : Finset ℕ}

def repeaters (q : ℝ) (W : Finset ℕ) := W.filter fun w => ¬clean q w

theorem repeat_count (q : ℝ) (W : Finset ℕ) :
    ((repeaters q W).card:ℝ) ≤ ∑ p ∈ medium q, ((multiples W (p^2)).card:ℝ) := by
  have hs : repeaters q W ⊆ (medium q).biUnion (fun p => multiples W (p^2)) := by
    intro w hw
    obtain ⟨h,h'⟩ := mem_filter.mp hw
    unfold clean at h'
    push Not at h'
    obtain ⟨p,hp,hd⟩ := h'
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨h,hd⟩⟩
  rw [← Nat.cast_sum,Nat.cast_le]
  exact (card_le_card hs).trans card_biUnion_le

theorem medium_size (q : ℝ) : ((medium q).card:ℝ) ≤ exp (Y q) := by
  have hs : medium q ⊆ Icc 1 ⌊exp (Y q)⌋₊ := by
    intro p hp
    have hl := (prime hp).pos
    have hu : (p:ℝ) ≤ exp (Y q) :=
      (log_le_iff_le_exp (by exact_mod_cast hl)).mp (ceiling hp)
    exact mem_Icc.mpr ⟨hl,Nat.le_floor hu⟩
  have ha := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at ha
  exact (Nat.cast_le.mpr ha).trans (Nat.floor_le (by positivity))

theorem single {p : ℕ} (hp : p ∈ medium q) :
    1 / ((p^2 : ℕ):ℝ) ≤ (p:ℝ)⁻¹ * exp (-exp q) := by
  have ht : 0 < (p:ℝ) := by exact_mod_cast (prime hp).pos
  have hh : exp q ≤ log p := (mem_segment.mp hp).2.1
  have he : (p:ℝ)⁻¹ ≤ exp (-exp q) := by
    rw [exp_neg]
    exact (inv_le_inv₀ ht (exp_pos _)).mpr ((le_log_iff_exp_le ht).mp hh)
  rw [Nat.cast_pow,sq,one_div,mul_inv]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem repeaters_le (hw : uniform W q δ C) (hc : 0 ≤ C) :
    ((repeaters q W).card:ℝ) ≤ C * N q * (mass (medium q) * exp (-exp q)) +
      exp (Y q) * (C * exp ((1-δ)*L q)) := by
  obtain ⟨A,ha,ha',hd⟩ := hw
  have hh (p) (hp : p ∈ medium q) :
      ((multiples W (p^2)).card:ℝ) ≤
        C * N q * ((p:ℝ)⁻¹ * exp (-exp q)) + C * exp ((1-δ)*L q) := by
    have he := (abs_le.mp (hd _ (pow_pos (prime hp).pos 2))).2
    refine le_trans (le_add_of_sub_left_le he) ?_
    apply add_le_add _ le_rfl
    rw [div_eq_mul_one_div]
    exact mul_le_mul ha' (single hp) (by positivity) (ha.trans ha')
  refine (repeat_count q W).trans ((sum_le_sum hh).trans ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (medium_size q) (by positivity))

end Size

end BeyondBox.Pairs
