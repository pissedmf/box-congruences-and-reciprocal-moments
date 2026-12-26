module

public import BeyondBox.Eliminant.Line

/-!
# Diagonal scaling and the character of a high-coefficient eliminant
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BeyondBox.Taylor
open scoped Classical

namespace BeyondBox.Eliminant

variable {F E : Type} [Field F] [Field E] {m J N : ℕ}

variable [CharZero E] [IsAlgClosed E]
variable (f : Fin 2 → E[X]) {v : E[X]}

def weight (J N : ℕ) := (∑ i : Fin J, N/(i.val+1)) * N^(J-1)

def cost (J m N : ℕ) := J * (N/(m+1)) * N^(J-1)

omit [CharZero E] in
theorem lifts (hJ : 0 < J) (hN : ∀ j, 0 < j → j ≤ J → j ∣ N) (a : E) :
    (0 < N) → ∃ b : Fin J → E, (∀ i, b i ^ (i.val+1) = a) ∧
      (∏ i, b i)^(N^J) = a^weight J N := by
  intro hp
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq a hp
  refine ⟨fun i => t^(N/(i.val+1)),fun i => ?_,?_⟩
  · rw [← pow_mul,Nat.div_mul_cancel (hN _ (Nat.succ_pos _) i.isLt),ht]
  rw [prod_pow_eq_pow_sum,weight,← ht,← pow_mul,← pow_mul]
  congr 1
  rw [show N^J = N * N^(J-1) by rw [← pow_succ',Nat.sub_add_cancel hJ],mul_left_comm]

theorem invariance (P : MvPolynomial (Params J) ℚ)
    (hJ : 0 < J) (hp : 0 < N) (hN : ∀ j, 0 < j → j ≤ J → j ∣ N)
    (hn : ∀ u : E[X], u.eval 0 = 0 → u.coeff 1 ≠ 0 →
      value P (readPair J (compose f u)) ≠ 0)
    (hs : ∀ (b : Fin J → E) y, (∀ k : Tags m J, ∀ z,
      high y k z = high (readPair J f) k (fun i => b i*z i)) →
      value P y = (∏ i, b i)^(N^J) * value P (readPair J f))
    (hv : v.eval 0 = 0) (ha : v.coeff 1 ≠ 0 ∨ v = 0) :
    value P (readPair J (compose f v)) =
      value P (readPair J f) * v.coeff 1 ^ weight J N := by
  obtain ⟨b,hb,he⟩ := lifts hJ hN (v.coeff 1) hp
  have hc : value P (readPair J (compose f v)) =
      value P (readPair J (compose f (C (v.coeff 1) * X))) := by
    rcases ha with ha|rfl
    · exact unchanged f _ hn hv ha
    simp
  rw [hc,hs b _ (diagonal f _ _ hb),he,mul_comm]

end BeyondBox.Eliminant
