module

public import BeyondBox.FibreFamily.RationalField
public import BeyondBox.FibreFamily.Pure
public import BeyondBox.Size.Equation

/-!
# Residue partials produce independent first variations
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K ι : Type} [Field K] {D : Scale K} {A : Subfield K}
  {z x : K} {p : K[X]} {S : Set K} {w : ι → ground D A}

theorem unit_columns {k : Type} [Field k] {τ : Type} [Fintype τ]
    (q : τ → Polynomial k) (c : τ → ℕ)
    (h : ∀ i j, (q i).coeff (c j) = if j = i then 1 else 0) :
    LinearIndependent k q := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  have hh := congrArg (fun f : Polynomial k => f.coeff (c j)) ha
  rw [finsetSum_coeff,coeff_zero] at hh
  simpa only [AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,h,
    mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true] using hh

theorem Integral.vary {C : Derivation ℤ K K} (h : Integral D A p)
    (hc : Allowed D A z S C) : Integral D A (Jacobian.vary C p) :=
  ⟨fun i => hc.ground _ (h.mem i),fun i => hc.good _ _ (h.high i)⟩

theorem GaussField.row (G : GaussField D A z)
    {ℓ : ℕ} [CharP K ℓ] (hs : ∀ y ∈ S, ∃ t : K, t^ℓ = y)
    (h : Integral D A p)
    (hc : ∀ C, Allowed D A z S C → C x = (vary C p).eval z)
    (B : Derivation ℤ (ground D A) (ground D A)) :
    ∃ q ∈ possible D A x z S (D.red (D.inside G.high)),
      ∀ j, q.coeff j = B (h.reduce.coeff j) := by
  let E := G.expansion
  obtain ⟨C,hC,hb⟩ := G.extend hs (E.lift B) (E.preserve B)
  let h' := h.vary hC
  obtain ⟨y,hy,hr⟩ := h'.evaluate G.high
  refine ⟨h'.reduce,⟨C,hC,y,(hc _ hC).trans hy.symm,hr⟩,?_⟩
  intro j
  rw [h'.coeff,h.coeff]
  let u : A := ⟨_,h.mem j⟩
  refine Eq.trans ?_ (E.reduce B u (h.high j))
  apply Subtype.ext
  exact congrArg D.red (Subtype.ext (hb u))

theorem GaussField.independent (G : GaussField D A z)
    {ℓ : ℕ} [CharP K ℓ] (hs : ∀ y ∈ S, ∃ t : K, t^ℓ = y)
    (h : Integral D A p)
    (hc : ∀ C, Allowed D A z S C → C x = (vary C p).eval z)
    {I : Finset ι} (col : ι → ℕ)
    (hm : ∀ i ∈ I, h.reduce.coeff (col i) = w i)
    (ha : Active w I) {r : ℕ} (hr : r+1 ≤ I.card) :
    Indep D A x z S r := by
  obtain ⟨f⟩ : Nonempty (Fin (r+1) ↪ ↥I) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hr)
  choose B hb using fun i => ha _ (f i).property
  choose q hq hq' using fun i => G.row hs h hc (B i)
  refine ⟨_,G.free,q,unit_columns q (fun i => col (f i)) ?_,hq⟩
  intro i j
  rw [hq',hm _ (f j).property,hb i _ (f j).property]
  simp

theorem transfer {x y : K} {r : ℕ} (h : Indep D A x z S r)
    (he : ∀ B, Allowed D A z S B → B y = B x) :
    Indep D A y z S r := by
  obtain ⟨T,hT,q,hq,hmem⟩ := h
  refine ⟨T,hT,q,hq,fun i => ?_⟩
  obtain ⟨B,hB,u,hu,hv⟩ := hmem i
  exact ⟨B,hB,u,(he B hB).trans hu,hv⟩

/-- First fix the base root on the displacement polynomial. Until it
is fixed, differentiating the Laurent base point may produce poles. -/
theorem fix_root {r : ℕ} {a : K} (ha : a ∈ A)
    (Q : Equation D A z (insert a (insert a S)))
    (h : Indep D A ((Q.move 0).eval z) z S (r+1)) :
    Indep D A (Q.point 0) z (insert a S) r := by
  apply transfer (h.fix ha)
  intro B hB
  have hb : Allowed D A z (insert a (insert a S)) B := by simpa using hB
  rw [Q.equation hb,evaluate _ hB.fixed]

end BeyondBox.FibreFamily
