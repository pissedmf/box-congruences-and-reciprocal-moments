module

public import BoxMoments.Dimension.Family

/-!
# The finite fibre over the marked origin suffices for a dimension bound
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BoxMoments.Dimension
open scoped Classical

namespace BeyondBox.PlaneGlobal

variable {k σ ι : Type} [Field k] [IsAlgClosed k] [Finite σ]

theorem constant_on_prime (P : Ideal (MvPolynomial σ k)) [hp : P.IsPrime]
    (f : MvPolynomial σ k)
    (h : ((fun z => eval z f) '' zeroLocus k P).Finite)
    {x y : σ → k} (hx : x ∈ zeroLocus k P) (hy : y ∈ zeroLocus k P) :
    eval x f = eval y f := by
  let s := h.toFinset
  have hm : (∏ a ∈ s, (f - C a)) ∈ P := by
    have he : vanishingIdeal k (zeroLocus k P) = P :=
      (vanishingIdeal_zeroLocus_eq_radical P).trans hp.radical
    rw [← he,mem_vanishingIdeal_iff]
    intro z hz
    rw [map_prod,aeval_eq_eval]
    have hu : eval z f ∈ s := h.mem_toFinset.mpr ⟨z,hz,rfl⟩
    exact prod_eq_zero hu (by rw [map_sub,eval_C,sub_self])
  obtain ⟨a,_,ha⟩ := (hp.prod_mem_iff).mp hm
  have ez {z} (hz : z ∈ zeroLocus k P) : eval z f = a := by
    have := mem_zeroLocus_iff.mp hz _ ha
    rwa [aeval_eq_eval,map_sub,eval_C,sub_eq_zero] at this
  exact (ez hx).trans (ez hy).symm

/-- Apply Krull's height theorem after cutting the image to a finite set.
On a prime through the origin, each coordinate of that image is constant. -/
theorem finite_image_cut {J : Type} [Fintype J]
    {I : Ideal (MvPolynomial σ k)} {x : σ → k} (hx : x ∈ zeroLocus k I)
    (g : J → MvPolynomial σ k) (hg : ∀ j, eval x (g j) = 0)
    (f : ι → MvPolynomial σ k)
    (h : ((fun z => eval z ∘ f) '' {z ∈ zeroLocus k I | ∀ j, eval z (g j) = 0}).Finite)
    (hs : {z ∈ zeroLocus k I | (∀ j, eval z (g j) = 0) ∧
      eval z ∘ f = eval x ∘ f}.Finite) :
    (atIdeal I x).height ≤ Fintype.card J := by
  let ψ := Ideal.Quotient.mk I
  have hψ : Function.Surjective ψ := Ideal.Quotient.mk_surjective
  let S := univ.image (ψ ∘ g)
  have hp := at_prime hx
  apply le_trans (b := (S.card:ℕ∞))
  swap
  · exact Nat.cast_le.mpr (card_image_le.trans (le_of_eq card_univ))
  apply Ideal.height_le_card_of_mem_minimalPrimes_span_finset
  refine ⟨⟨hp,Ideal.span_le.mpr ?_⟩,?_⟩
  · rintro _ H
    obtain ⟨j,_,rfl⟩ := mem_image.mp H
    apply Ideal.mem_map_of_mem
    rw [mem_vanishingIdeal_iff]
    rintro _ rfl
    rw [aeval_eq_eval]
    exact hg j
  intro Q hQ hle
  let P := Ideal.comap ψ Q
  have hpr : P.IsPrime := hQ.1.comap ψ
  have hI : I ≤ P := by
    intro t ht
    change ψ t ∈ Q
    rw [show ψ t = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ht]
    exact Q.zero_mem
  have hP : P ≤ vanishingIdeal k {x} := by
    apply (Ideal.comap_mono (f := ψ) hle).trans
    rw [atIdeal,Ideal.comap_map_of_surjective _ hψ,
      show Ideal.comap ψ ⊥ = I from Ideal.mk_ker]
    exact sup_le le_rfl (fun t ht => mem_vanishingIdeal_iff.mpr (by
      rintro _ rfl
      exact mem_zeroLocus_iff.mp hx t ht))
  have hxp : x ∈ zeroLocus k P :=
    mem_zeroLocus_iff.mpr fun t ht => mem_vanishingIdeal_iff.mp (hP ht) x rfl
  have hcut : zeroLocus k P ⊆ {z ∈ zeroLocus k I | ∀ j, eval z (g j) = 0} := by
    intro z hz
    refine ⟨zeroLocus_anti_mono hI hz,fun j => ?_⟩
    rw [← aeval_eq_eval]
    apply mem_zeroLocus_iff.mp hz
    exact hQ.2 (Ideal.subset_span (show ψ (g j) ∈ S from mem_image.mpr ⟨j,mem_univ _,rfl⟩))
  have hfin : (zeroLocus k P).Finite := by
    apply hs.subset
    intro z hz
    refine ⟨(hcut hz).1,(hcut hz).2,funext fun i => ?_⟩
    apply constant_on_prime P (f i) _ hz hxp
    apply (h.image (fun r => r i)).subset
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨_,⟨w,hcut hw,rfl⟩,rfl⟩
  have he : P = Ideal.comap ψ (atIdeal I x) :=
    (maximal P hfin).eq_of_le (hp.comap ψ).ne_top (Ideal.comap_mono hle)
  exact (Ideal.comap_le_comap_iff_of_surjective ψ hψ _ _).mp he.ge

end BeyondBox.PlaneGlobal
