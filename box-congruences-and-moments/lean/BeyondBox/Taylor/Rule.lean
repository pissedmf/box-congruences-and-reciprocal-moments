module

public import BeyondBox.Taylor.Mod

/-!
# A finite exponential for a field derivation
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Jet
open scoped Classical

namespace BeyondBox.Taylor

variable {F : Type*} [Field F] {n m J : ℕ} {p q x y : F[X]}

variable [CharZero F] {D B : Derivation ℤ F F} {u v : F}

def expansion (D : Derivation ℤ F F) (J : ℕ) (u : F) : F[X] :=
  ∑ i ∈ range (J+1), monomial i (jet D i u / (i.factorial : F))

omit [CharZero F] in
theorem coeff (D : Derivation ℤ F F) (u : F) (hi : n ≤ J) :
    (expansion D J u).coeff n = jet D n u / (n.factorial : F) := by
  rw [expansion,finsetSum_coeff,sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_of_le hi))]
  · simp
  intro j _ hj
  rw [coeff_monomial,Finsupp.single_eq_of_ne (Ne.symm hj)]

omit [CharZero F] in
@[simp] theorem zero (D : Derivation ℤ F F) (u : F) (J : ℕ) :
    (expansion D J u).eval 0 = u := by
  rw [← coeff_zero_eq_eval_zero,coeff _ _ (Nat.zero_le J)]
  simp

theorem diff (D : Derivation ℤ F F) (u : F) (hn : n < J) :
    Same n (derivative (expansion D J u)) (expansion D J (D u)) := by
  rw [same_iff]
  intro i hi
  rw [coeff_derivative,coeff _ _ (show i+1 ≤ J by omega),coeff _ _ (by omega),
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_comm (_+1:F),← div_div,
    div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero i)]
  rfl

omit [CharZero F] in
theorem fixed (h : D u = 0) (J : ℕ) : expansion D J u = C u := by
  rw [expansion,sum_range_succ']
  have hz : ∀ i, jet D (i+1) u = 0 := by
    intro i
    induction i with
    | zero => exact h
    | succ i ih => rw [step _ (i+1),ih,map_zero]
  simp [hz]

omit [CharZero F] in
theorem plus (D : Derivation ℤ F F) (u v : F) (J : ℕ) :
    expansion D J (u+v) = expansion D J u + expansion D J v := by
  have ha : ∀ i, jet D i (u+v) = jet D i u + jet D i v := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [step,ih,map_add,step,step]
  simp only [expansion,ha,add_div,map_add,sum_add_distrib]

theorem product (D : Derivation ℤ F F) (u v : F) (hn : n ≤ J) :
    Same n (expansion D J (u*v)) (expansion D J u * expansion D J v) := by
  induction n generalizing u v with
  | zero => apply Same.origin; simp
  | succ n ih =>
    apply Same.integrate (by simp)
    rw [derivative_mul]
    refine (diff _ _ hn).trans ?_
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,plus,add_comm,mul_comm v]
    exact ((ih _ _ (Nat.le_of_succ_le hn)).trans ((diff D u hn).symm.mul (.refl _))).add
      ((ih _ _ (Nat.le_of_succ_le hn)).trans ((Same.refl _).mul (diff D v hn).symm))

end BeyondBox.Taylor
