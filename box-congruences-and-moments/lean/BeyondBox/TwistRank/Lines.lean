module

public import BeyondBox.TwistRank.Product
public import BeyondBox.TwistKummer.Presentation
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Rational changes of variable on two binary forms
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.TwistRank

open BeyondBox.GranvilleTwists BeyondBox.TwistKummer

structure Mobius where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  nonsingular : a*d-b*c ≠ 0

namespace Mobius

variable (M N : Mobius) {g h : ℕ}

def num := C M.a * X + C M.b
def den := C M.c * X + C M.d

def At (t u : ℚ) := M.den.eval t ≠ 0 ∧ M.num.eval t = u*M.den.eval t

theorem unique {t u v : ℚ} (hu : M.At t u) (hv : M.At t v) : u = v :=
  mul_right_cancel₀ hu.1 (hu.2.symm.trans hv.2)

theorem finite_agreement (hne : M.num*N.den ≠ N.num*M.den) :
    {t | ∃ u, M.At t u ∧ N.At t u}.Finite := by
  refine (finite_setOfPred_isRoot (sub_ne_zero.mpr hne)).subset ?_
  rintro t ⟨u, h₁,h₂⟩
  change (M.num*N.den-N.num*M.den).eval t = 0
  rw [eval_sub,eval_mul,eval_mul,h₁.2,h₂.2]
  ring

def affine (F : BinaryForm g) := F.poly.map (Int.castRingHom ℚ)

def pull (G : BinaryForm h) : ℚ[X] :=
  ∑ j ∈ G.poly.support, C (G.poly.coeff j : ℚ) * M.num^j * M.den^(2*h+2-j)

theorem eval_pull (G : BinaryForm h) {t u : ℚ} (htu : M.At t u) :
    (M.pull G).eval t = (affine G).eval u * M.den.eval t^(2*h+2) := by
  rw [pull,eval_finsetSum,affine,eval_map,eval₂_eq_sum,Polynomial.sum_def,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hl : i ≤ 2*h+2 := (le_natDegree_of_mem_supp i hi).trans (by
    rcases G.degree with h'|h' <;> omega)
  have hm : M.den.eval t^i * M.den.eval t^(2*h+2-i) = M.den.eval t^(2*h+2) := by
    rw [← pow_add, Nat.add_sub_of_le hl]
  rw [eval_mul,eval_mul,eval_C,eval_pow,eval_pow,htu.2,mul_pow,mul_assoc,
    mul_assoc,hm]
  simp [mul_assoc]

def Equivalent (F : BinaryForm g) (G : BinaryForm h) :=
  g = h ∧ ∃ a : ℚ, a ≠ 0 ∧ M.pull G = C (a^2)*affine F

theorem graph (F : BinaryForm g) (G : BinaryForm h)
    (hs : Squarefree (M.pull G))
    (hd : (M.pull G).natDegree = 2*h+1 ∨ (M.pull G).natDegree = 2*h+2)
    (u v : ℚ[X]) (hv : v ≠ 0) (he : u^2 = affine F*M.pull G*v^2) :
    LinearGraph (M.Equivalent F G) := by
  refine LinearGraph.of_product _ _ _ _ F.reduced hs hv he ?_
  intro a ha h
  refine ⟨?_,a,ha,h⟩
  have e := congrArg Polynomial.natDegree h
  rw [natDegree_C_mul (pow_ne_zero _ ha), natDegree_map_eq_of_injective
    (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective)] at e
  rcases F.degree with hF|hF <;> omega

theorem label {F : BinaryForm g} {G : BinaryForm h} (he : M.Equivalent F G)
    {t u : ℚ} (htu : M.At t u) (ht : F.value t.num t.den ≠ 0) :
    kernel (F.value t.num t.den) = kernel (G.value u.num u.den) := by
  obtain ⟨-,a,ha,hEq⟩ := he
  have hh := M.eval_pull G htu
  rw [hEq,eval_mul,eval_C] at hh
  have hd : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have hd' : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have hm := htu.1
  refine kernel_scale ht (q := (a*(u.den : ℚ)^(h+1)) /
    ((t.den : ℚ)^(g+1)*M.den.eval t^(h+1))) (div_ne_zero (mul_ne_zero ha (pow_ne_zero _ hd'))
    (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hm))) ?_
  have hz : ((t.den : ℚ)^(g+1)*M.den.eval t^(h+1))^2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hm))
  rw [div_pow,← mul_div_assoc,eq_div_iff hz,G.evaluate,F.evaluate,
    mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,
    show (g+1)*2 = 2*g+2 by omega, show (h+1)*2 = 2*h+2 by omega]
  unfold affine at hh
  calc
    _ = ((G.poly.map (Int.castRingHom ℚ)).eval u * M.den.eval t^(2*h+2)) *
        ((t.den : ℚ)^(2*g+2)*(u.den : ℚ)^(2*h+2)) := by ring
    _ = _ := by rw [← hh]; ring

end Mobius
end BeyondBox.TwistRank
