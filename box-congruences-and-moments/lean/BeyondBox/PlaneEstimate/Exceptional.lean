module

public import BeyondBox.PlaneEstimate.Descent
public import BeyondBox.PlaneEstimate.Bridge
public import BeyondBox.PlaneEstimate.Singular

/-!
# Deleting singularities and exceptional origins on a geometric component
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.ExpansionReduction
open scoped Classical

namespace BeyondBox.PlaneEstimate

open scoped Polynomial.Bivariate

variable {p k d : ℕ} [Fact p.Prime] {F : (Geo p)[X][Y]}
  {G : MV (ZMod p)} {u : Geo p}

def raised (x : ZMod p × ZMod p) := up p ∘ pair x

theorem raised_injective : Function.Injective (raised (p := p)) := by
  intro x y he
  exact Prod.ext ((up p).injective (congrFun he 0)) ((up p).injective (congrFun he 1))

def Captures (P : MV (Geo p)) (k : ℕ) (S : Finset (Fin 2 → Geo p)) : Prop :=
  ∀ j : Fin 2 → ℕ, (∀ i, j i ≤ k) → ∀ f, Osculation.Excess P j f →
    (fun i => (f i).eval 0) ∈ S

theorem not_exceptional {P : MV (Geo p)} {S : Finset (Fin 2 → Geo p)}
    {z : Fin 2 → Geo p} (hs : Captures P k S) (hf : Osculation.PathFree P)
    (hd : MvPolynomial.eval z (MvPolynomial.pderiv 0 P) ≠ 0) (hx : z ∉ S)
    (κ : Fin 2 → ℕ) (hκ : ∀ i, κ i ≤ k) : ¬ Osculation.Exceptional P z κ := by
  rintro ⟨f,he,⟨hh,hx'⟩,j,hj⟩
  have hm : Osculation.SmoothAt P f := by
    refine ⟨0,?_⟩
    rw [Osculation.grad_eval,funext he]
    exact hd
  exact hx ((funext he) ▸ hs κ hκ f ⟨hh,hm,hx',fun hz => hj (hf f hz j)⟩)

theorem eval_up (G : MV (ZMod p)) (x : ZMod p × ZMod p) :
    MvPolynomial.eval (raised x) (G.map (up p)) =
      up p (MvPolynomial.eval (pair x) G) := by
  rw [MvPolynomial.eval_map,← MvPolynomial.eval₂_id,MvPolynomial.eval₂_comp_left]
  rfl

theorem regular_at {x : ZMod p × ZMod p} {S : Finset (Fin 2 → Geo p)}
    (hf : PathFree F) (hu : u ≠ 0) (hG : G.map (up p) = MvPolynomial.C u * convertEq F)
    (hs : Captures (G.map (up p)) k S) (hx : raised x ∉ S)
    (hz : value F (up p x.1) (up p x.2) = 0)
    (hd : value (derivative F) (up p x.1) (up p x.2) ≠ 0) :
    Regular k G (pair x) := by
  have hv : MvPolynomial.eval (raised x) (MvPolynomial.pderiv 0 (G.map (up p))) ≠ 0 := by
    rw [hG,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_C,zero_mul,zero_add,convert_derivative,
      map_mul,MvPolynomial.eval_C,convert_value]
    exact mul_ne_zero hu hd
  refine ⟨?_,⟨0,?_⟩,fun κ _ hκ => not_exceptional hs (rigid hu hG hf) hv hx κ hκ⟩
  · apply (up p).injective
    rw [← eval_up,hG,map_mul,MvPolynomial.eval_C,convert_value,map_zero]
    exact (congrArg (u * ·) hz).trans (mul_zero _)
  · rw [MvPolynomial.pderiv_map,eval_up] at hv
    exact fun he => hv (by rw [he,map_zero])

def kept (E : Finset (ZMod p × ZMod p)) (F : (Geo p)[X][Y]) (S : Finset (Fin 2 → Geo p)) :=
  E.filter fun z => value (derivative F) (up p z.1) (up p z.2) ≠ 0 ∧ raised z ∉ S

theorem count_after {A B : Finset (ZMod p)} (h : BoxDeg F d) (hp : d < p)
    (hir : Irreducible F) (hf : PathFree F) (hn : F.natDegree ≠ 0)
    (S : Finset (Fin 2 → Geo p)) :
    (sites p A B F).card ≤ (kept (sites p A B F) F S).card + (2*d^3 + S.card) := by
  let E := sites p A B F
  let T := E.filter fun z => value (derivative F) (up p z.1) (up p z.2) = 0
  let U := E.filter fun z => raised z ∈ S
  have hu : U.card ≤ S.card := card_le_card_of_injOn raised
    (fun _ h => (mem_filter.mp h).2) raised_injective.injOn
  have he : E ⊆ kept E F S ∪ (T ∪ U) := by
    intro z hz
    by_cases ht : value (derivative F) (up p z.1) (up p z.2) = 0
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,ht⟩))
    by_cases hv : raised z ∈ S
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hz,hv⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hz,ht,hv⟩)
  exact (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le T U).trans
      (Nat.add_le_add (critical_bound h hp hir hf hn) hu)) _))

end BeyondBox.PlaneEstimate
