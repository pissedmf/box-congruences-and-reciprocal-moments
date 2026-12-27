module

public import BeyondBox.PlaneEstimate.Base

/-!
# Polynomial coordinates for the plane chart
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.PlaneEstimate

open MvPolynomial BeyondBox.ExpansionReduction

abbrev monomials (d : ℕ) := Grid.simplex (Fin 2) d

abbrev Parameters (d : ℕ) := ↥(monomials d)

abbrev Symbols (d : ℕ) := MvPolynomial (Parameters d ⊕ Sigma PlaneRows) ℤ

variable {d p : ℕ} [Fact p.Prime]

def eqn {R : Type} [CommRing R] (c : Parameters d → R) : MvPolynomial (Fin 2) R :=
  Grid.poly (monomials d) (fun e => if h : e ∈ monomials d then c ⟨e,h⟩ else 0)

def universal (d : ℕ) : MvPolynomial (Fin 2) (Symbols d) :=
  eqn (fun e => X (.inl e))

def point (d : ℕ) (i : Fin 2) : Symbols d := X (.inr ⟨i,()⟩)

def atSite (c : Parameters d → ZMod p) (y : Values PlaneRows p) : Symbols d →+* ZMod p :=
  eval₂Hom (Int.castRingHom _) (Sum.elim c (fun j : Sigma PlaneRows => y j.1 j.2))

theorem realize {G : MvPolynomial (Fin 2) (ZMod p)} (hG : G.totalDegree ≤ d) :
    ∃ c : Parameters d → ZMod p, eqn c = G := by
  refine ⟨fun m => Grid.array G m,?_⟩
  apply MvPolynomial.ext
  intro m
  obtain ⟨e,rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective m
  rw [eqn,Grid.coeff_poly]
  by_cases he : e ∈ monomials d
  · rw [ite_eq_left he,dite_eq_left he]
    rfl
  · rw [ite_eq_right he]
    exact (of_not_not (fun hn => he (Grid.simplex_supported hG e hn))).symm

omit [Fact p.Prime] in
theorem degree_eqn (c : Parameters d → ZMod p) : (eqn c).totalDegree ≤ d := by
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro m hm
  obtain ⟨e,rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective m
  rw [mem_support_iff,eqn,Grid.coeff_poly] at hm
  split_ifs at hm with he
  · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Grid.mem_simplex.mp he
  contradiction

theorem specialize (c : Parameters d → ZMod p) (y : Values PlaneRows p) :
    (universal d).map (atSite c y) = eqn c := by
  apply MvPolynomial.ext
  intro m
  obtain ⟨e,rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective m
  rw [coeff_map,universal,eqn,eqn,Grid.coeff_poly,Grid.coeff_poly]
  by_cases he : e ∈ monomials d
  · simp [he,atSite]
  · simp [he]

theorem substitute (c : Parameters d → ZMod p) (y : Values PlaneRows p)
    (P : MvPolynomial (Fin 2) (Symbols d)) :
    atSite c y (eval (point d) P) = eval (coord y) (P.map (atSite c y)) := by
  have hz : atSite c y ∘ point d = coord y := by
    funext i
    simp [point,coord,atSite]
  rw [eval_map,← eval₂_id,eval₂_comp_left,hz]
  rfl

theorem criterion (c : Parameters d → ZMod p) (y : Values PlaneRows p) (κ : Fin 2 → ℕ) :
    ¬ Osculation.Exceptional ((eqn c).map (up p)) (up p ∘ coord y) κ ↔
      ∃ f ∈ Osculation.tests (universal d) (point d) κ, atSite c y f ≠ 0 := by
  have h := Osculation.criterion (universal d) (point d) κ ((up p).comp (atSite c y))
  have hz : (up p).comp (atSite c y) ∘ point d = up p ∘ coord y := by
    funext i
    simp [point,atSite,coord]
  rw [← MvPolynomial.map_map,specialize,hz] at h
  have he (x : ZMod p) : up p x = 0 ↔ x = 0 := by rw [← map_zero (up p), (up p).injective.eq_iff]
  simp only [RingHom.comp_apply,ne_eq,he] at h
  exact h

end BeyondBox.PlaneEstimate
