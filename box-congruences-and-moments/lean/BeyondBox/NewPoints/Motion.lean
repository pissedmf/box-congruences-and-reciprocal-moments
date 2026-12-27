module

public import BeyondBox.NewPoints.Sextic
public import BeyondBox.NewPoints.Orbit
public import Mathlib.RingTheory.AdjoinRoot

/-!
# The action on any irreducible fibre has trivial stabilizer
-/

@[expose] public section

noncomputable section

open Polynomial Equiv BeyondBox.NewPoints.Triangle
open scoped Classical

namespace BeyondBox.NewPoints.Sextic

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem fibre_relation (t : K) (x : U L) :
    aeval x.val (F t) = 0 ↔ (algebraMap K L t)^2 = 1 + J x.val := by
  rw [← Triangle.lift]
  simp only [F,q,_root_.map_add,_root_.map_mul,_root_.map_one,_root_.map_pow,
    aeval_C,aeval_X,_root_.map_sub]
  constructor <;> intro h <;> linear_combination -h

theorem non_pole (t : K) {x : L} (h : aeval x (F t) = 0) :
    x ≠ 0 ∧ x ≠ -1 := by
  simp only [F,q,_root_.map_add,_root_.map_mul,_root_.map_one,_root_.map_pow,
    aeval_C,aeval_X,_root_.map_sub] at h
  constructor <;> intro hx <;> rw [hx] at h <;> norm_num at h

theorem std_map (f : L →ₐ[K] L) {x y : U L} (h : f x.val = y.val) (i : Fin 3) :
    f (std x i) = std y i := by
  fin_cases i <;> simp [std,h]

theorem move_map (f : L →ₐ[K] L) {x y : U L} (h : f x.val = y.val)
    (σ : Perm (Fin 3)) : f (move σ x).val = (move σ y).val := by
  simp only [move,shape,Function.comp_apply,map_div₀,_root_.map_sub,std_map f h]

private def triple (K : Type) [Field K] : Fin 3 → K[X] := ![X,0,-1]

private theorem triple_eval (x : U L) (i : Fin 3) :
    aeval x.val (triple K i) = std x i := by
  fin_cases i <;> simp [std,triple]

private theorem triple_degree (K : Type) [Field K] (i j : Fin 3) :
    (triple K i - triple K j).natDegree ≤ 1 := by
  have h (k : Fin 3) : (triple K k).natDegree ≤ 1 := by
    fin_cases k <;> simp [triple]
  exact (natDegree_sub_le _ _).trans (max_le (h _) (h _))

/-- Clearing denominators in a fixed point equation produces
a polynomial of degree at most two, before any specialization. -/
private def obstruction (K : Type) [Field K] (σ : Perm (Fin 3)) : K[X] :=
  (triple K (σ.symm 0) - triple K (σ.symm 1)) -
    X * (triple K (σ.symm 1) - triple K (σ.symm 2))

private theorem obstruction_degree (K : Type) [Field K] (σ : Perm (Fin 3)) :
    (obstruction K σ).natDegree ≤ 2 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le ((triple_degree K _ _).trans (by decide))
  have hx : (X : K[X]).natDegree ≤ 1 := by simp
  exact natDegree_mul_le.trans (Nat.add_le_add hx (triple_degree K _ _))

private theorem obstruction_eval (σ : Perm (Fin 3)) (x : U L) :
    aeval x.val (obstruction K σ) = 0 ↔ move σ x = x := by
  have hd : std x (σ.symm 1) - std x (σ.symm 2) ≠ 0 :=
    sub_ne_zero.mpr ((std_inj x).ne (σ.symm.injective.ne (by decide)))
  simp only [obstruction,_root_.map_sub,_root_.map_mul,aeval_X,triple_eval,
    sub_eq_zero,← div_eq_iff hd]
  change (move σ x).val = x.val ↔ _
  exact ⟨Subtype.ext,fun e => congrArg Subtype.val e⟩

variable (t : K) [Fact (Irreducible (F t))]

def generator : U (AdjoinRoot (F t)) :=
  ⟨AdjoinRoot.root (F t),non_pole t (by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self])⟩

theorem generator_relation :
    (algebraMap K (AdjoinRoot (F t)) t)^2 = 1 + J (generator t).val := by
  apply (fibre_relation t _).mp
  change aeval (AdjoinRoot.root (F t)) (F t) = 0
  rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]

/-- A fixed point at the generator would force the same transformation
to fix every shape in the coefficient field. -/
theorem free [CharZero K] (σ : Perm (Fin 3)) (h : move σ (generator t) = generator t) :
    σ = 1 := by
  have hz : obstruction K σ = 0 := by
    have he := (obstruction_eval (K := K) σ (generator t)).mpr h
    change aeval (AdjoinRoot.root (F t)) (obstruction K σ) = 0 at he
    rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero] at he
    by_contra hn
    have ht := (natDegree_le_of_dvd he hn).trans (obstruction_degree K σ)
    rw [(data t).2] at ht
    contradiction
  apply faithful K
  apply Equiv.ext
  intro x
  change move σ x = move 1 x
  rw [move_one, ← obstruction_eval (K := K),hz,_root_.map_zero]

end BeyondBox.NewPoints.Sextic
