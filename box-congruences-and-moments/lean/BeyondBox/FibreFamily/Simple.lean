module

public import BeyondBox.Jacobian.Partial
public import BeyondBox.Jacobian.Derivations
public import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# Prescribed partials on residue fields and the one-step inseparable loss
-/

@[expose] public section

noncomputable section

open Finset Polynomial IntermediateField Module
open scoped Classical

namespace BeyondBox.FibreFamily

variable {ι F L : Type*} [Field F] [Field L] [Algebra F L]

/-- Coordinate functionals realized by derivations. -/
def Active (z : ι → F) (I : Finset ι) : Prop :=
  ∀ i ∈ I, ∃ D : Derivation ℤ F F, ∀ j ∈ I, D (z j) = if j = i then 1 else 0

theorem Active.shear {z : ι → F} {I : Finset ι} (h : Active z I) (c : F) :
    ∃ J ⊆ I, I.card ≤ J.card + 1 ∧
      ∀ i ∈ J, ∃ D : Derivation ℤ F F, D c = 0 ∧
        ∀ j ∈ J, D (z j) = if j = i then 1 else 0 := by
  by_cases hn : ∃ i ∈ I, ∃ D : Derivation ℤ F F, D c ≠ 0 ∧
      ∀ j ∈ I, D (z j) = if j = i then 1 else 0
  · obtain ⟨k,hk,B,hb,hB⟩ := hn
    refine ⟨I.erase k,erase_subset _ _,by rw [card_erase_add_one hk],?_⟩
    intro i hi
    obtain ⟨D,hD⟩ := h i (mem_of_mem_erase hi)
    refine ⟨D - (D c / B c) • B,?_,?_⟩
    · rw [sub_apply,smul_apply,smul_eq_mul,div_mul_cancel₀ _ hb,sub_self]
    intro j hj
    obtain ⟨hne,hm⟩ := mem_erase.mp hj
    rw [sub_apply,smul_apply,hD j hm,hB j hm,ite_eq_right hne,smul_zero,sub_zero]
  refine ⟨I,Subset.rfl,Nat.le_succ _,?_⟩
  intro i hi
  obtain ⟨D,hD⟩ := h i hi
  exact ⟨D,by_contra fun hne => hn ⟨i,hi,D,hne,hD⟩,hD⟩

open Jacobian in
theorem extend_simple (x : L) (hx : IsIntegral F x) {N : ℕ} {c : F}
    (hm : minpoly F x = X ^ N - C c) {D : Derivation ℤ F F} (h : D c = 0) :
    ∃ B : Derivation ℤ F⟮x⟯ F⟮x⟯,
      ∀ a : F, B (algebraMap F F⟮x⟯ a) = algebraMap F F⟮x⟯ (D a) := by
  let pb := IntermediateField.adjoin.powerBasis hx
  let f := (aeval pb.gen : F[X] →ₐ[F] F⟮x⟯).toRingHom.toIntAlgHom
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨p,hp⟩ := pb.exists_eq_aeval' y
    exact ⟨p,hp.symm⟩
  have hz : vary D X = 0 := by
    ext n
    rw [coeff_vary,coeff_X,coeff_zero]
    split <;> simp
  have hk : vary D (minpoly F x) = 0 := by
    rw [hm,map_sub,Derivation.leibniz_pow,hz,vary_constant,h]
    simp
  have hd : ∀ q : F[X], f q = 0 → f (vary D q) = 0 := by
    intro q hq
    have hdiv : minpoly F pb.gen ∣ q := minpoly.dvd_iff.mpr hq
    rw [show pb.gen = AdjoinSimple.gen F x from rfl, minpoly_gen] at hdiv
    obtain ⟨p,rfl⟩ := hdiv
    have hm' : f (minpoly F x) = 0 := aeval_gen_minpoly F x
    rw [Derivation.leibniz,hk,smul_zero,add_zero,smul_eq_mul,map_mul,hm',zero_mul]
  refine ⟨Derivation.liftOfSurjective hf hd,fun a => ?_⟩
  have ha (b : F) : f (C b) = algebraMap F F⟮x⟯ b := aeval_C _ _
  rw [← ha a]
  refine (Derivation.liftOfSurjective_apply (f := f) hf hd (C a)).trans ?_
  rw [vary_constant,ha]

theorem Active.adjoin {z : ι → F} {I : Finset ι} (h : Active z I)
    (x : L) (hx : IsIntegral F x) {N : ℕ} {c : F}
    (hm : minpoly F x = X ^ N - C c) :
    ∃ J ⊆ I, I.card ≤ J.card + 1 ∧
      Active (fun i => algebraMap F F⟮x⟯ (z i)) J := by
  obtain ⟨J,hJ,hcard,hD⟩ := h.shear c
  refine ⟨J,hJ,hcard,?_⟩
  intro i hi
  obtain ⟨D,hd,hj⟩ := hD i hi
  obtain ⟨B,hB⟩ := extend_simple x hx hm hd
  refine ⟨B,fun j hj' => ?_⟩
  rw [hB,hj j hj']
  split <;> simp

end BeyondBox.FibreFamily
