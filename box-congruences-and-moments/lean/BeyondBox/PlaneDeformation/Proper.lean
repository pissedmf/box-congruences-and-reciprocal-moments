module

public import BeyondBox.PlaneDeformation.Record
public import BeyondBox.Sparse.Scalar
public import BeyondBox.BaseCase.Uniform

/-!
# Proper scalar images control all determinant scores
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.PlaneDeformation

open Sparse BeyondBox.Height PlaneEstimate
open Module

namespace Proper

variable {I : Type} [Fintype I] [DecidableEq I] {g : Widths I}
  {p : ℕ} [Fact p.Prime] {a : (I → ℤ) →+ (Unit → ZMod p)}

def read : (Unit → ZMod p) →+ ZMod p := Pi.evalAddMonoidHom _ ()

theorem injective : Function.Injective (read (p := p)) := by
  intro x y e
  funext i
  cases i
  exact e

theorem scalar (h : Set.InjOn a g.grid) :
    Set.InjOn (fun x => read (a x)) g.grid :=
  fun _ hx _ hy e => h hx hy (injective e)

theorem card (h : Set.InjOn a g.grid) : g.grid.card ≤ p := by
  have hs := card_le_card_of_injOn (fun x => read (a x))
    (fun _ _ => mem_univ _) (scalar h)
  rwa [card_univ,ZMod.card] at hs

theorem width (h : Set.InjOn a g.grid) (i : I) : g.side i ≤ p := by
  refine le_trans ?_ (card h)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Widths.grid_sites,sites_card,BoxMoments.volume,vol]
  change (g.side i:ℝ) ≤ ∏ j, (g.side j:ℝ)
  rw [← Nat.cast_prod,Nat.cast_le]
  exact single_le_prod (f := g.side) (fun j _ => g.pos j) (mem_univ i)

theorem bounded {t : ℝ} (h : Set.InjOn a g.grid)
    (hv : (g.grid.card:ℝ) ≤ (p:ℝ)^t)
    (U : Submodule ℝ (Space I)) (hU : IsZLattice ℝ (g.lattice U)) :
    g.score U a t ≤ Inputs.cap I := by
  have he := phi_le_map g.grid a t read injective
  rw [prime_phi _ g.grid_nonempty (scalar h)] at he
  have hp : 0 < (p:ℝ)^t := Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  rw [max_eq_left ((div_le_one hp).mpr hv)] at he
  have hd := g.determinant_le U a 0 t
  rw [phi_translate] at hd
  have hdim := U.finrank_le.trans_eq finrank_euclideanSpace
  exact hd.trans (mul_le_mul (Cut.geometric_bounds hdim).1
    (he.trans (Cut.threshold_one _ _)) (phi_nonneg _ _ _)
    (zero_le_one.trans (Cut.one_le_geometric _)))

end Proper

end BeyondBox.PlaneDeformation
