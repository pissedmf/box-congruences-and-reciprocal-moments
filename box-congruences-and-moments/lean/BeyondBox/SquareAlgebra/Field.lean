module

public import BeyondBox.SquareAlgebra.Maximal

/-!
# The number field cut out by the displayed quintic
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra.Example

open Module Polynomial NumberField

def fieldPoly : ℚ[X] := G.map (algebraMap ℤ ℚ)

instance : Fact (Irreducible fieldPoly) := ⟨G_irreducible_rat⟩

abbrev K := AdjoinRoot fieldPoly

def y : K := AdjoinRoot.root fieldPoly

theorem root_eq : g y = 0 := by
  have he : aeval y G = 0 := by
    rw [y, AdjoinRoot.aeval_eq_of_algebra]
    exact AdjoinRoot.mk_self
  simpa [G, g, map_ofNat] using he

theorem degree : fieldPoly.natDegree = 5 := by
  rw [fieldPoly, G_monic.natDegree_map, G_degree]

def power : Basis (Fin 5) ℚ K :=
  (AdjoinRoot.powerBasis (show fieldPoly ≠ 0 from G_irreducible_rat.ne_zero)).basis.reindex
    (finCongr degree)

theorem power_eq (i : Fin 5) : power i = y ^ i.val := by
  rw [power, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

theorem quintic : finrank ℚ K = 5 := by
  rw [finrank_eq_card_basis power, Fintype.card_fin]

theorem explicit_basis :
    ∃ E : Basis (Fin 5) ℤ (𝓞 K), ∀ i, (E i : K) = family y (a₁₁ y) (b y) i :=
  (integral_basis power power_eq root_eq).1

theorem field_discriminant : NumberField.discr K = 6425743146039331975249 :=
  (integral_basis power power_eq root_eq).2.trans (by decide)

end BeyondBox.SquareAlgebra.Example
