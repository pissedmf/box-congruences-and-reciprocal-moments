module

public import BeyondBox.CurveValuation.Balance
public import BeyondBox.CurveValuation.Extend
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Disc models over arbitrary coefficient fields
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Discs
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F E : Type} [Field F] [Field E] {D : Value F} {V : Value E}
  {φ : F →+* E}

theorem gauss_preserved (h : ∀ a, V.v (φ a) = D.v a) (r : ℝ) (p : F[X]) :
    (V.gauss r).v (p.map φ) = (D.gauss r).v p := by
  by_cases hp : p = 0
  · rw [hp,Polynomial.map_zero,Poly.zero,Poly.zero]
  obtain ⟨n,hn,he⟩ := V.selected r ((Polynomial.map_ne_zero_iff φ.injective).mpr hp)
  rw [coeff_map,map_ne_zero_iff _ φ.injective] at hn
  rw [coeff_map,h] at he
  refine le_antisymm ?_ (by rw [he]; exact D.upper r n hn)
  obtain ⟨j,hj,hg⟩ := D.selected r hp
  have ht := V.upper r (p := p.map φ) j (by
    rw [coeff_map]
    exact (map_ne_zero_iff _ φ.injective).mpr hj)
  rwa [coeff_map,h,← hg] at ht

def Poly.descend (P : Poly V) (h : ∀ a, V.v (φ a) = D.v a) : Poly D where
  v p := P.v (p.map φ)
  constant x := by rw [map_C,P.constant,h]
  mul hp hq := by
    rw [Polynomial.map_mul]
    exact P.mul ((Polynomial.map_ne_zero_iff φ.injective).mpr hp)
      ((Polynomial.map_ne_zero_iff φ.injective).mpr hq)
  add hp hq hs := by
    have hn := (Polynomial.map_ne_zero_iff φ.injective).mpr hs
    rw [Polynomial.map_add] at hn ⊢
    exact P.add ((Polynomial.map_ne_zero_iff φ.injective).mpr hp)
      ((Polynomial.map_ne_zero_iff φ.injective).mpr hq) hn

namespace Marking

variable (M : Marking F)

def pull (φ : F →+* E) : Marking E where
  J := M.J
  p j := (M.p j).map φ
  w := M.w
  a := M.a
  pos := M.pos

theorem realize (D : Value F) {s : ℝ} (hs : 0 < s) :
    ∃ A : Marks, (∑ i, A.w i) = 2 + ∑ j, (M.p j).natDegree * (2 * M.w j) ∧
      A.value * s = ∑ j, M.a j * ((D.gauss s).v (M.p j) - (D.gauss 0).v (M.p j)) ∧
      ∀ d : A.Disc, ∃ P : Poly D, |P.v X| ≤ d.cost*s ∧ max 0 (-P.v X) = d.loss*s ∧
        (∀ j, M.w j * |P.v (M.p j) - (D.gauss 0).v (M.p j)| ≤ d.cost*s) ∧
        d.change * s = ∑ j, M.a j * (P.v (M.p j) - (D.gauss 0).v (M.p j)) := by
  let φ := algebraMap F (AlgebraicClosure F)
  obtain ⟨V,hV⟩ := D.extend (AlgebraicClosure F)
  let N := M.pull φ
  have he := gauss_preserved (φ := φ) hV
  refine ⟨N.marks V hs,?_,?_,fun d => ?_⟩
  · refine N.mass.trans ?_
    congr 1
    apply sum_congr rfl
    intro j _
    change (((M.p j).map φ).natDegree:ℝ) * (2*M.w j) = _
    rw [natDegree_map]
  · refine (N.zero_change (D := V) hs).trans ?_
    apply sum_congr rfl
    intro j _
    change M.a j * ((V.gauss s).v ((M.p j).map φ) -
      (V.gauss 0).v ((M.p j).map φ)) = _
    rw [he,he]
  obtain ⟨P,hx,hl,hw,hg⟩ := N.all_discs d
  refine ⟨P.descend hV,?_,?_,?_,hg.trans ?_⟩
  · change |P.v (X.map φ)| ≤ _
    rwa [map_X]
  · change max 0 (-P.v (X.map φ)) = _
    rwa [map_X]
  · intro j
    rw [← he]
    exact hw j
  apply sum_congr rfl
  intro j _
  rw [← he]
  rfl

end Marking

end BeyondBox.CurveValuation
