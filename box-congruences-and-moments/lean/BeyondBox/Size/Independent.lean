module

public import BeyondBox.Size.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.RingTheory.Algebraic.Basic

/-!
# Linear independence after reduction
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Size

variable {k K L : Type*} [Field k] [Field K] [Field L] {r W : ℕ}

theorem different {ι : Type*} [Fintype ι] (Q : ι → Polynomial k)
    (hq : ∀ i, Q i ≠ 0) (hd : Function.Injective (fun i => (Q i).natDegree)) :
    LinearIndependent k Q := by
  by_contra h
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp h
  let S := univ.filter fun i => g i ≠ 0
  obtain ⟨j,hj,hm⟩ := exists_max_image S (fun i => (Q i).natDegree)
    ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  have hh := congrArg (fun P : k[X] => P.coeff (Q j).natDegree) hg
  rw [finsetSum_coeff,sum_eq_single_of_mem j (mem_univ _),coeff_zero,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul] at hh
  · exact (mul_ne_zero (mem_filter.mp hj).2 (leadingCoeff_ne_zero.mpr (hq j))) hh
  intro l _ hl
  by_cases hz : g l = 0
  · rw [hz,zero_smul,coeff_zero]
  have he := (hm _ (mem_filter.mpr ⟨mem_univ l,hz⟩)).lt_of_ne (fun e => hl (hd e))
  rw [AddMonoidAlgebra.coeff_smul_apply,coeff_eq_zero_of_natDegree_lt he,smul_zero]

theorem many (p : Fin (r+1) → Polynomial k) (hp : ∀ i, p i ≠ 0)
    (hd : StrictMono (fun i => (p i).natDegree)) :
    LinearIndependent k (products (W := W) p) := by
  apply different
  · rintro (_|⟨i,j⟩)
    · exact pow_ne_zero _ (hp _)
    exact mul_ne_zero (pow_ne_zero _ (hp _)) (pow_ne_zero _ (hp _))
  have he : (fun i => (products (W := W) p i).natDegree) =
      cost (W := W) (fun i => (p i).natDegree) := by
    funext i
    match i with
    | none => rw [products,cost,natDegree_pow,mul_comm]
    | some (i,j) =>
      rw [products,cost,natDegree_mul (pow_ne_zero _ (hp _)) (pow_ne_zero _ (hp _)),
        natDegree_pow,natDegree_pow,mul_comm (W-j.val),mul_comm j.val]
  rw [he]
  exact distinct hd

theorem many_values [Algebra k L] {T : L} (hT : Transcendental k T)
    (p : Fin (r+1) → Polynomial k) (hp : ∀ i, p i ≠ 0)
    (hd : StrictMono (fun i => (p i).natDegree)) :
    LinearIndependent k (products (W := W) (fun i => aeval T (p i))) := by
  have he : products (W := W) (fun i => aeval T (p i)) =
      (aeval T).toLinearMap ∘ products (W := W) p := by
    funext i
    rcases i with _|⟨i,j⟩ <;> simp [products]
  rw [he]
  apply (many p hp hd).map'
  rw [LinearMap.ker_eq_bot]
  exact (injective_iff_map_eq_zero _).mpr fun p hz => by_contra fun h => hT ⟨p,h,hz⟩

end BeyondBox.Size
