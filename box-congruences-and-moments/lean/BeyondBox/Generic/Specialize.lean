module

public import BeyondBox.Generic.Tangent

/-!
# Descent of a lift to one site
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Generic

variable {ι σ η I R L : Type*} [Fintype ι] [Fintype σ] [Fintype η]
  [CommRing R] [Field L] {F : I → Type*} [∀ x, Field (F x)] {a : ℕ}

theorem specialize_lift (q : (∀ i, F i) →+* L) (hq : Function.Surjective q)
    (P : σ → MvPolynomial ι (∀ i, F i)) (f : ι → Polynomial (∀ i, F i)) (π : η → ι)
    (h : Lift (fun s => (P s).map q) (push q f) π a) :
    ∃ x, Lift (fun s => (P s).map (proj F x)) (push (proj F x) f) π a := by
  obtain ⟨b,hb,hp,ht⟩ := h
  choose B hB he using fun j i => preimage q hq (b j i) (hb j i)
  let E (z : η × (σ ⊕ η)) : Polynomial (∀ i, F i) := Sum.elim
    (fun s => lin (P s) f (B z.1))
    (fun i => C ((B z.1 (π i)).coeff 0 - (if i = z.1 then 1 else 0))) z.2
  have hz (z) : (E z).map q = 0 := by
    rcases z with ⟨j,s|i⟩
    · change (lin _ _ _).map _ = _
      rw [map_lin,show push q (B j) = b j from funext (he j)]
      exact ht j s
    · change (C _).map _ = _
      rw [map_C,map_sub,← coeff_map,he,coeff_zero_eq_eval_zero,hp]
      split_ifs <;> simp
  obtain ⟨x,hx⟩ := common q E hz
  refine ⟨x,fun j => push (proj F x) (B j),fun j i => natDegree_map_le.trans (hB j i),
    fun j i => ?_,fun j s => ?_⟩
  · have hi := hx (j,.inr i)
    change (C _).map _ = _ at hi
    rw [map_C,map_sub,← coeff_map,coeff_zero_eq_eval_zero,C_eq_zero,sub_eq_zero] at hi
    unfold push
    simpa [apply_ite] using hi
  · rw [← map_lin]
    exact hx (j,.inl s)

end BeyondBox.Generic
