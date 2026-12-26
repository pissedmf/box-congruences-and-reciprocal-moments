module

public import BeyondBox.Eliminant.Alternative

/-!
# A dyadic lower bound for the weight to degree ratio
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BeyondBox.Taylor
open scoped Classical

namespace BeyondBox.Eliminant

variable {F E : Type} [Field F] [Field E] {m J N : ℕ}

theorem harmonic (s : ℕ) (hN : ∀ j, 0 < j → j ≤ 2^s → j ∣ N) :
    s*N ≤ (∑ i ∈ range (2^s), N/(i+1)) * 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have he : 2^(s+1) = 2^s + 2^s := by rw [pow_succ,mul_two]
    rw [he] at hN ⊢
    rw [Nat.succ_mul s,sum_range_add,add_mul]
    refine Nat.add_le_add (ih fun j hj hl => hN _ hj (by omega)) ?_
    calc
      N = (∑ _ ∈ range (2^s), N / (2^s + 2^s)) * 2 := by
        rw [sum_const,card_range,smul_eq_mul,mul_comm (2^s),mul_assoc,mul_two,
          Nat.div_mul_cancel (hN _ (by positivity) le_rfl)]
      _ ≤ _ := Nat.mul_le_mul_right _ (sum_le_sum fun i hi =>
        Nat.div_le_div_left (by rw [mem_range] at hi;omega) (Nat.succ_pos _))

theorem choose_order (C D : ℕ) :
    ∃ J m N, 0 < J ∧ 0 < N ∧ (∀ j, 0 < j → j ≤ J → j ∣ N) ∧
      D*m ≤ J ∧ cost J m N * C < weight J N := by
  let s := (D+1)*C*2+1
  let J := 2^s
  let m := J/(D+1)
  let N := J.factorial
  have hp := Nat.factorial_pos J
  have hN : ∀ j, 0 < j → j ≤ J → j ∣ N := fun _ h h' => Nat.dvd_factorial h h'
  refine ⟨J,m,N,by unfold J; positivity,hp,hN,?_,?_⟩
  · exact (Nat.mul_le_mul_right m (Nat.le_succ D)).trans (Nat.mul_div_le _ _)
  rw [cost,weight,Fin.sum_univ_eq_sum_range (fun i => N / (i+1)),
    mul_right_comm _ (N^(J-1))]
  apply Nat.mul_lt_mul_of_pos_right _ (pow_pos hp _)
  apply Nat.lt_of_mul_lt_mul_right (a := 2)
  have he : J * (N/(m+1)) ≤ (D+1)*N := by
    calc
      _ ≤ (D+1)*(m+1) * (N/(m+1)) :=
        Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ J (Nat.succ_pos D)).le
      _ ≤ _ := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  calc
    _ ≤ (D+1)*N*C*2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)
    _ = (D+1)*C*2*N := by ring
    _ < s*N := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hp
    _ ≤ _ := harmonic _ hN

end BeyondBox.Eliminant
