module

public import BeyondBox.Mixed.Affine
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Descent of the product over the roots, including split factors

Squarefreeness over a finite field gives exactly d distinct roots.
Frobenius permutes them. This descends the entire polynomial, including
the constant level, to the prime field.
-/

@[expose] public section

noncomputable section

open Finset Matrix MvPolynomial
open scoped Classical

namespace BeyondBox.Mixed

variable {p d : ℕ} [Fact p.Prime] {ι : Type*}
  {L : Type*} [Field L] [Algebra (ZMod p) L] [CharP L p]
  {f : Polynomial (ZMod p)} {t : ZMod p}

theorem descend (P : MvPolynomial ι L) (h : P.map (frobenius L p) = P) :
    ∃ Q : MvPolynomial ι (ZMod p), Q.map (algebraMap (ZMod p) L) = P := by
  let φ := algebraMap (ZMod p) L
  have hc (m) : ∃ c, φ c = P.coeff m := by
    have he : (P.coeff m)^p = P.coeff m := by
      rw [← frobenius_def,← coeff_map,h]
    exact (show (⊥ : Subfield L) ≤ φ.fieldRange from bot_le)
      ((Subfield.mem_bot_iff_pow_eq_self L p).mpr he)
  choose c hc using hc
  refine ⟨∑ m ∈ P.support, monomial m (c m),?_⟩
  rw [map_sum]
  exact (sum_congr rfl (g := fun m => monomial m (P.coeff m)) (fun m _ =>
    (map_monomial φ m _).trans (congrArg (monomial m) (hc m)))).trans
      (support_sum_monomial_coeff P)

omit [CharP L p] in
theorem roots [IsAlgClosed L] (hs : Squarefree f) (hd : f.natDegree = d) :
    Nonempty (Fin d ≃ f.rootSet L) := by
  have he := Polynomial.card_rootSet_eq_natDegree (K := L)
    (PerfectField.separable_iff_squarefree.mpr hs) (IsAlgClosed.splits _)
  exact ⟨(Fintype.equivFinOfCardEq (he.trans hd)).symm⟩

def values (e : Fin d ≃ f.rootSet L) (i : Fin d) : L := (e i).val

theorem permutes (e : Fin d ≃ f.rootSet L) :
    ∃ π : Equiv.Perm (Fin d), ∀ i, frobenius L p (values e i) = values e (π i) := by
  let σ : L →ₐ[ZMod p] L :=
    { toRingHom := frobenius L p
      commutes' := fun r => DFunLike.congr_fun
        (RingHom.ext_zmod ((frobenius L p).comp (algebraMap (ZMod p) L))
          (algebraMap (ZMod p) L)) r }
  have h (x : f.rootSet L) : σ x.val ∈ f.rootSet L := by
    obtain ⟨hn,hz⟩ := Polynomial.mem_rootSet.mp x.property
    rw [Polynomial.mem_rootSet,Polynomial.aeval_algHom_apply,hz,map_zero]
    exact ⟨hn,rfl⟩
  let g (x : f.rootSet L) : f.rootSet L := ⟨σ x.val,h x⟩
  have hi : Function.Injective g :=
    fun x y he => Subtype.ext (σ.injective (congrArg Subtype.val he))
  let τ := Equiv.ofBijective g ⟨hi,Finite.surjective_of_injective hi⟩
  refine ⟨(e.trans τ).trans e.symm,fun i => ?_⟩
  change σ (e i).val = (e (e.symm (τ (e i)))).val
  rw [e.apply_symm_apply]
  rfl

end BeyondBox.Mixed
