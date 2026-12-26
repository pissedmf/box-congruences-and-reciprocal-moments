module

public import BeyondBox.Osculation.Projection
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Uniform bounds for smooth starting points of inexact contacts
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Generic BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.Osculation

variable {R F : Type*} [CommRing R] [Field F] {e n : ℕ}

theorem univariate {H : MvPolynomial Unit F} (h : H ≠ 0) :
    ∃ S : Finset F, S.card ≤ H.totalDegree ∧
      ∀ x, MvPolynomial.eval (fun _ => x) H = 0 → x ∈ S := by
  let f := MvPolynomial.uniqueAlgEquiv F Unit H
  have hf : f ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.uniqueAlgEquiv F Unit).injective).mpr h
  have hv := leadingCoeff_ne_zero.mpr hf
  rw [leadingCoeff] at hv
  unfold f at hv
  rw [MvPolynomial.coeff_uniqueAlgEquiv] at hv
  have hd : f.natDegree ≤ H.totalDegree := by
    have h₁ : Finsupp.degree (Finsupp.single (default : Unit) f.natDegree) ≤ H.totalDegree :=
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hv)
    rwa [Finsupp.degree_single] at h₁
  refine ⟨f.roots.toFinset,f.roots.toFinset_card_le.trans ((card_roots' f).trans hd),?_⟩
  intro x hx
  rw [Multiset.mem_toFinset,mem_roots hf]
  exact (MvPolynomial.eval₂_const_uniqueAlgEquiv (φ := RingHom.id F)).trans hx

universe v

theorem single (e : ℕ) (d : Fin 2 → ℕ) :
    ∃ b : ℕ, ∀ (L : Type v) [Field L], (∀ m : ℕ, 0 < m → m ≤ b → (m : L) ≠ 0) →
      ∀ P : Plane L, P.totalDegree ≤ e →
      ∃ S : Finset (Fin 2 → L), S.card ≤ b ∧
        ∀ f, Excess P d f → (fun j => (f j).eval 0) ∈ S := by
  choose b hb using threshold.{v} e d
  refine ⟨(∑ i, b i) + ∏ i, b i,fun L _ hL P hd => ?_⟩
  choose H hH h₁ h₂ using fun i => hb i L (fun m hm hl =>
    hL m hm (hl.trans ((single_le_sum (f := b) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans (Nat.le_add_right _ _)))) P hd
  choose S hs hS using fun i => univariate (hH i)
  refine ⟨Fintype.piFinset S,?_,fun f hf => Fintype.mem_piFinset.mpr fun i => ?_⟩
  · rw [Fintype.card_piFinset]
    exact (prod_le_prod (fun i _ => (hs i).trans (h₁ i))).trans (Nat.le_add_left _ _)
  exact hS i _ (h₂ i _ ⟨f,rfl,hf⟩)

/-- Uniformity in both caps. The equation can vary arbitrarily with the
field. The only geometric restriction is smoothness at the starting point. -/
theorem bound (e k : ℕ) :
    ∃ b : ℕ, ∀ (L : Type v) [Field L], (∀ m : ℕ, 0 < m → m ≤ b → (m : L) ≠ 0) →
      ∀ P : Plane L, P.totalDegree ≤ e →
      ∃ S : Finset (Fin 2 → L), S.card ≤ b ∧
        ∀ d : Fin 2 → ℕ, (∀ j, d j ≤ k) → ∀ f, Excess P d f → (fun j => (f j).eval 0) ∈ S := by
  choose b hb using fun t : Fin 2 → Fin (k+1) => single.{v} e (fun i => (t i).val)
  refine ⟨∑ i, b i,fun L _ hL P hd => ?_⟩
  choose S hs hv using fun i => hb i L (fun m hm hl => hL m hm
    (hl.trans (single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)))) P hd
  refine ⟨univ.biUnion S,card_biUnion_le.trans (sum_le_sum fun i _ => hs i),?_⟩
  intro d h f hf
  let t (i) : Fin (k+1) := ⟨d i,Nat.lt_succ_of_le (h i)⟩
  exact mem_biUnion.mpr ⟨t,mem_univ _,hv t f hf⟩

end BeyondBox.Osculation
