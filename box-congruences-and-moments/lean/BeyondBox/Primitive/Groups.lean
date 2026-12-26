module

public import BeyondBox.Primitive.Prime

/-!
# Grouping by the logarithm of the chosen prime
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Size

namespace Primitive

open Point

variable {β A B D : ℝ} {s : Finset Point}

variable {p : ℕ} {v w : Point} {P : ℝ} {S : Finset ℕ}

open PrimeBins Sieve

variable {U V : ℝ}

theorem series (n : ℕ) : ∑ i ∈ range n, exp (-(i:ℝ)) ≤ 2 := by
  have h (i : ℕ) (_ : i ∈ range n) :
      exp (-(i:ℝ)) ≤ 2 * (exp (-(i:ℝ)) - exp (-(↑(i+1:ℕ):ℝ))) := by
    rw [Nat.cast_succ,neg_add,exp_add,exp_neg 1]
    have ht := (inv_le_inv₀ (exp_pos 1) (by norm_num : (0:ℝ)<2)).mpr (by linarith [exp_one_gt_d9])
    nlinarith [mul_le_mul_of_nonneg_left ht (exp_pos (-(i:ℝ))).le]
  have hh := sum_le_sum h
  rw [← mul_sum,sum_range_sub' (fun i => exp (-(i:ℝ))),Nat.cast_zero,neg_zero,exp_zero] at hh
  linarith [exp_pos (-(n:ℝ))]

def groupIndex (U V : ℝ) (v : Point) :=
  ⌊log (choosePrime (segment U V) v.mul) - U⌋₊

theorem located (hu : 0 ≤ U) (h : present (segment U V) v.mul) :
    let p := choosePrime (segment U V) v.mul
    let i := groupIndex U V v
    i ∈ range ⌈V⌉₊ ∧ exp (U+i) ≤ p ∧ (p:ℝ) ≤ 3 * exp (U+i) := by
  intro p i
  obtain ⟨hp,hl,hr⟩ := mem_segment.mp (selected h).1
  have ht : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have ha : U+i ≤ log p := by
    have hd : (i:ℝ) ≤ log p-U := Nat.floor_le (sub_nonneg.mpr hl)
    linarith
  have hb : log p < U+i+1 := by
    have he : log p-U < i+1 := Nat.lt_floor_add_one _
    linarith
  refine ⟨mem_range.mpr (Nat.lt_ceil.mpr (by change log p < V at hr; linarith)),
    (le_log_iff_exp_le ht).mp ha,?_⟩
  have he := (log_lt_iff_lt_exp ht).mp hb
  rw [exp_add,mul_comm] at he
  exact he.le.trans (mul_le_mul_of_nonneg_right (by linarith [exp_one_lt_d9]) (exp_pos _).le)

theorem occupied (ha : 0 < A) (hb : 0 < B) (hd : 0 < D) (h : ∀ v ∈ s, In β A B D v)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hp : ∀ v ∈ s, present (segment U V) v.mul) :
    (s.card:ℝ) ≤ (V+1)*(24*A*B*D) + 12*(A+B)*exp (-U) := by
  have ht (v) (h : v ∈ s) := located hu (hp v h)
  have he := sum_fiberwise_of_maps_to (g := groupIndex U V)
    (fun v hv => (ht v hv).1) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  have hh (i) (_ : i ∈ range ⌈V⌉₊) :
      ((s.filter (fun v => groupIndex U V v = i)).card:ℝ) ≤
        24*A*B*D + 6*(A+B)*exp (-U)*exp (-(i:ℝ)) := by
    refine (group ha hb hd (fun _ h' => h _ (mem_filter.mp h').1)
      (choosePrime (segment U V)) (exp_pos (U+i)) ?_ ?_ ?_).trans_eq ?_
    · intro v h'
      rw [← (mem_filter.mp h').2]; exact (ht _ (mem_filter.mp h').1).2.1
    · intro v h'
      rw [← (mem_filter.mp h').2]; exact (ht _ (mem_filter.mp h').1).2.2
    · intro v h'
      have h₁ := selected (hp _ (mem_filter.mp h').1)
      exact ⟨(mem_segment.mp h₁.1).1,h₁.2⟩
    rw [div_eq_mul_inv,← exp_neg,neg_add,exp_add,mul_assoc]
    ring
  have hr := sum_le_sum hh
  rw [he,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,← mul_sum] at hr
  refine hr.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hv).le
    (by positivity)) ?_)
  exact (mul_le_mul_of_nonneg_left (series _) (by positivity)).trans_eq (by ring)

end Primitive

end BeyondBox.Pairs
