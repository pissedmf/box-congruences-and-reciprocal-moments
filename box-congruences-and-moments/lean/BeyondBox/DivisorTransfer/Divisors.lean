module

public import BeyondBox.DivisorTransfer.Blocks

/-!
# Turning the staircase sum into the divisor function
-/

@[expose] public section

noncomputable section

open Finset Real BeyondBox.HyperCompletion BeyondBox.Pairs.Size
open scoped Classical

namespace BeyondBox.DivisorTransfer

variable {q : ℕ} [NeZero q] {a x y : ZMod q}
variable {r i j d e n k u v m X Y N : ℕ} {B D L K H Z ρ : ℝ}

/-- Multiples of d in [1,N] indexed by zero-based offsets. -/
theorem by_column (F : ℕ → ℝ) (hd : 0 < d) (N : ℕ) :
    (∑ n ∈ Icc 1 N with d ∣ n, F n) =
    ∑ j ∈ range (N/d), F (d*(1+j)) := by
  symm
  refine sum_bij (fun j _ => d*(1+j)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact Nat.succ_le_of_lt (by positivity), ?_⟩,
      dvd_mul_right _ _⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp (by have := mem_range.mp hj; omega)
  · intro i _ j _ he
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hd he)
  · intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    obtain ⟨t, rfl⟩ := he
    have ht : 1 ≤ t := Nat.pos_of_ne_zero fun e => by
      have h := (mem_Icc.mp hn).1
      simp [e] at h
    have ht' : t ≤ N/d := (Nat.le_div_iff_mul_le hd).mpr (by
      rw [mul_comm]; exact (mem_Icc.mp hn).2)
    exact ⟨t-1,mem_range.mpr (by omega),by rw [Nat.add_sub_of_le ht]⟩

theorem divisor_range (hn : 0 < n) (hw : n ≤ X) :
    ((range X).filter (fun i => 1+i ∣ n)).card = n.divisors.card := by
  refine card_bij (fun i _ => 1+i) (fun i hi =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hi).2,hn.ne'⟩) (fun _ _ _ _ => Nat.add_left_cancel) ?_
  intro d hd
  have h := Nat.pos_of_mem_divisors hd
  have hl := (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1).trans hw
  exact ⟨d-1,mem_filter.mpr ⟨mem_range.mpr (by omega),
    by rw [Nat.add_sub_of_le h]; exact (Nat.mem_divisors.mp hd).1⟩,Nat.add_sub_of_le h⟩

omit [NeZero q] in
theorem as_divisor_sum (f : ZMod q → ℝ) (hw : N ≤ X) :
    stairs f (height N) 1 X 0 =
      ∑ n ∈ Icc 1 N, (n.divisors.card:ℝ)*f n := by
  calc
    _ = ∑ i ∈ range X, ∑ n ∈ Icc 1 N with 1+i ∣ n, f (n:ZMod q) := by
      refine sum_congr rfl fun i _ => ?_
      rw [by_column (fun n => f n) (by omega : 0 < 1+i)]
      have hi : 1 ≤ 1+i := by omega
      simp only [height, max_eq_left hi, Nat.sub_zero, Nat.cast_zero, zero_add,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    _ = _ := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨hn,hN⟩ := mem_Icc.mp hn
      rw [← sum_filter, sum_const,nsmul_eq_mul,divisor_range hn (hN.trans hw)]

end BeyondBox.DivisorTransfer
