module

public import BeyondBox.CurveValuation.Branch
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import BeyondBox.Discs.Weights

@[expose] public section

noncomputable section

section

/-!
# Divisor formula for the change of a polynomial along any marked disc
-/

open Polynomial Finset
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F : Type} [Field F] {D : Value F}

namespace Poly

variable (P : Poly D)

theorem zero : P.v 0 = 0 := by rw [← map_zero (C : F →+* F[X]),P.constant,D.zero]

theorem one : P.v 1 = 0 := by rw [← map_one (C : F →+* F[X]),P.constant,D.one]

theorem product {ι : Type} (s : Finset ι) (f : ι → F[X]) (hf : ∀ i ∈ s, f i ≠ 0) :
    P.v (∏ i ∈ s, f i) = ∑ i ∈ s, P.v (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,P.one]
  | @insert i s hi ih =>
    have ht (j) (hj : j ∈ s) := hf j (mem_insert_of_mem hj)
    rw [prod_insert hi,sum_insert hi,P.mul (hf i (mem_insert_self _ _)) (prod_ne_zero_iff.mpr ht),
      ih ht]

end Poly

namespace Point

abbrev Atom (p : F[X]) := Fin p.roots.toList.length

def root (p : F[X]) (i : Atom p) : F := p.roots.toList[i.val]

theorem split [IsAlgClosed F] (p : F[X]) :
    p = C p.leadingCoeff * ∏ i : Atom p, (X-C (root p i)) := by
  refine (IsAlgClosed.splits p).eq_prod_roots.trans ?_
  have he := Fin.prod_univ_fun_getElem p.roots.toList (fun a => X - C a)
  unfold Atom root
  rw [he]
  simp

theorem card_roots [IsAlgClosed F] (p : F[X]) :
    Fintype.card (Atom p) = p.natDegree := by
  unfold Atom
  rw [Fintype.card_fin,Multiset.length_toList,(IsAlgClosed.splits p).natDegree_eq_card_roots]

theorem expansion [IsAlgClosed F] (P : Poly D) (p : F[X]) (hp : p ≠ 0) :
    P.v p = D.v p.leadingCoeff + ∑ i : Atom p, P.v (X-C (root p i)) := by
  have hn (i : Atom p) (_ : i ∈ univ) : (X-C (root p i) : F[X]) ≠ 0 := X_sub_C_ne_zero _
  conv => lhs; rw [split p]
  rw [P.mul (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp)) (prod_ne_zero_iff.mpr hn),
    P.constant,P.product _ _ hn]

theorem baseline (a : F) : (D.gauss 0).v (X-C a) = min 0 (D.v a) := by
  rw [sub_eq_add_neg,← map_neg,D.linear,neg_eq_zero,D.neg]
  split
  · next h => rw [h,D.zero,min_self]
  rfl

theorem discrepancy [IsAlgClosed F] {x : Point D} {r : ℝ} {P : Poly D}
    (h : x.System r P) (p : F[X]) :
    P.v p - (D.gauss 0).v p =
      ∑ i : Atom p, (x.overlap (ofField D (root p i)) r - x.loss r) := by
  by_cases hp : p = 0
  · subst p
    rw [P.zero,(D.gauss 0).zero,sub_self]
    simp [Atom]
  rw [expansion P _ hp,expansion (D.gauss 0) _ hp,add_sub_add_left_eq_sub,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [h _,baseline]
  ring

end Point

end BeyondBox.CurveValuation

end

section

/-!
# A simultaneous finite marking of roots, poles and the two distinguished directions
-/

open Polynomial Finset BeyondBox.Discs
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F : Type} [Field F] {D : Value F} {s : ℝ}

namespace Value

def scaled (D : Value F) (hs : 0 < s) : Order F where
  v x := D.v x / s
  neg x := by rw [D.neg]
  add := by
    intro x y hx hy he
    have h := D.add hx hy he
    rcases min_le_iff.mp h with h|h
    · exact (min_le_left _ _).trans (div_le_div_of_nonneg_right h hs.le)
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_right h hs.le)

theorem normalized (D : Value F) (hs : 0 < s) (x y : F) (r : ℝ) :
    (D.scaled hs).common x y r = D.order.common x y (r*s) / s := by
  by_cases h : x = y
  · simp [Order.common,h,hs.ne']
  rw [Order.common,Order.common,ite_eq_right h,ite_eq_right h]
  change min r (max 0 (D.v (x-y)/s)) = min (r*s) (max 0 (D.v (x-y))) / s
  have ha : max 0 (D.v (x-y)/s) = max 0 (D.v (x-y)) / s := by
    rcases le_total 0 (D.v (x-y)) with hv|hv
    · rw [max_eq_right hv,max_eq_right (div_nonneg hv hs.le)]
    rw [max_eq_left hv,max_eq_left (div_nonpos_of_nonpos_of_nonneg hv hs.le),zero_div]
  rw [ha]
  rcases le_total (r*s) (max 0 (D.v (x-y))) with hv|hv
  · rw [min_eq_left hv,min_eq_left ((le_div_iff₀ hs).mpr hv),mul_div_cancel_right₀ _ hs.ne']
  rw [min_eq_right hv,min_eq_right ((div_le_iff₀ hs).mpr hv)]

end Value

structure Marking (F : Type) [Field F] where
  J : Type
  [finite : Fintype J]
  p : J → F[X]
  w : J → ℝ
  a : J → ℝ
  pos : ∀ j, 0 < w j

attribute [instance] Marking.finite

namespace Marking

variable (M : Marking F)

abbrev Label := Bool ⊕ Σ j : M.J, Point.Atom (M.p j) × Bool

def position (D : Value F) : M.Label → Point D
  | .inl b => if b then Point.infinity D else Point.ofField D 0
  | .inr ⟨j,i,b⟩ => if b then Point.infinity D else Point.ofField D (Point.root (M.p j) i)

def weight : M.Label → ℝ
  | .inl _ => 1
  | .inr ⟨j,_⟩ => M.w j

def signed : M.Label → ℝ
  | .inl _ => 0
  | .inr ⟨j,_,b⟩ => if b then -M.a j else M.a j

theorem divisor : ∑ i, M.signed i = 0 := by
  simp [Label,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type,signed]

theorem mass [IsAlgClosed F] :
    ∑ i, M.weight i = 2 + ∑ j, (M.p j).natDegree * (2 * M.w j) := by
  simp [Label,Fintype.sum_sum_type,Fintype.sum_sigma,weight,one_add_one_eq_two]
  refine sum_congr rfl fun j _ => ?_
  rw [← (IsAlgClosed.splits (M.p j)).natDegree_eq_card_roots,mul_assoc]

abbrev marks (D : Value F) (hs : 0 < s) : Marks where
  I := M.Label
  D := (D.scaled hs).discs (fun i => (M.position D i).side) (fun i => (M.position D i).z)
  o := .inl false
  b := .inl true
  separate := by simp [Order.discs,position,Point.side_zero,Point.infinity]
  w := M.weight
  pos := by
    rintro (_|⟨j,_⟩)
    · exact one_pos
    exact M.pos _
  a := M.signed
  divisor := M.divisor

theorem depth (D : Value F) (hs : 0 < s) (i j : M.Label) (r : ℝ) :
    (M.marks D hs).D.atDepth i j r =
      (M.position D i).overlap (M.position D j) (r*s) / s := by
  simp only [marks,Order.discs,Point.overlap,D.normalized]
  split <;> simp

end Marking

end BeyondBox.CurveValuation

end
