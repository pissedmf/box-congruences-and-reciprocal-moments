module

public import BeyondBox.FibreFamily.Hilbert
public import BeyondBox.FibreFamily.Lift
public import BeyondBox.FibreFamily.Budget
public import BeyondBox.FibreFamily.Rank
public import BeyondBox.FibreFamily.Contact

/-!
# The geometric degree bound gives linearly many variations
-/

@[expose] public section

noncomputable section

open Finset Module Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {A : Subfield K}
  {z r : K} {m d b N ℓ : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m}

/-- Choosing the more numerous block can be done before adjoining any
inseparable coordinates. -/
theorem choose_block {ι : Type} (s : Finset ι) (j : ι → Fin 2) :
    ∃ a, s.card ≤ 2 * (s.filter (fun i => j i = a)).card := by
  have he := card_filter_add_card_filter_not (s := s) (fun i => j i = 0)
  have ha : s.filter (fun i => ¬ j i = 0) = s.filter (fun i => j i = 1) :=
    filter_congr fun i _ => by omega
  rw [ha] at he
  by_cases h : s.card ≤ 2 * (s.filter (fun i => j i = 0)).card
  · exact ⟨0,h⟩
  exact ⟨1,by omega⟩

/-- Branch data at the generic point of the chosen special component.
The rational residue subfield comes from lifting a coordinate
transcendence basis together with the base root. The subspace is the
generic function field before passing to the completion. -/
structure Branch {α : ℝ} (M : Motion R α) (d N : ℕ) where
  P : Subfield K
  [extension : Algebra (ground D P) (ground D A)]
  [tower : IsScalarTower (ground D P) (ground D A) D.Res]
  [finite : FiniteDimensional (ground D P) (ground D A)]
  generic : Submodule P K
  [small : Module.Finite P generic]
  residues : ∀ x : ground D A, (x : D.Res) ∈ reduction D P generic
  hilbert : Hilbert generic (d^(4*m+2))
  k : Type
  [field : Field k]
  [constant : Algebra k (ground D P)]
  n : ℕ
  basis : Fin n → ground D P
  free : AlgebraicIndependent k basis
  generates : IntermediateField.adjoin k (Set.range basis) = ⊤
  low : Finset (Fin n)
  slot : Fin n → ℕ
  cutoff : ∀ i ∈ low, slot i * R.den ≤ M.cap
  identify : ∀ i ∈ low, M.integral.reduce.coeff (slot i) =
    algebraMap (ground D P) (ground D A) (basis i)
  many : 8*m ≤ (2*low.card)*N

attribute [instance] Branch.extension Branch.tower Branch.finite Branch.small
  Branch.field Branch.constant

theorem Branch.independent {α : ℝ} {M : Motion R α} (W : Branch M d N)
    (G : GaussField D A z) [CharP K ℓ] [ExpChar (ground D A) ℓ]
    (hd : 0 < d) (hp : ℓ.Prime) (hn : 0 < N) (hm : 2*N ≤ m)
    (hl : d^(12*N) ≤ ℓ) :
    Indep D A (M.move.eval z) z ∅ (m/N+2) := by
  obtain ⟨J,hJ,hdeg,hpart⟩ := many_partials (ground D A) hp W.low W.free W.generates
  have hs := residue_degree D W.P A W.generic W.residues
  have hsize := loss hd hp hn hm W.many le_rfl hl (hdeg.trans (hs.trans W.hilbert.projection))
  apply G.independent (ℓ := ℓ) (fun y h => False.elim h) M.integral_move
    (fun C hC => evaluate C hC.fixed M.move) W.slot _ hpart hsize
  intro i hi
  exact (M.low (W.cutoff i (hJ hi))).trans (W.identify i (hJ hi))

theorem Branch.point (C : Contact R γ d b) (W : Branch (C.motion 0) d N)
    (G : GaussField D A z) [CharP K ℓ] [ExpChar (ground D A) ℓ]
    (hd : 0 < d) (hp : ℓ.Prime) (hn : 0 < N) (hm : 2*N ≤ m)
    (hl : d^(12*N) ≤ ℓ) :
    Indep D A ((C.cleared z).point 0) z (insert r ∅) (m/N+1) :=
  fix_root R.ground (C.cleared z) (W.independent G hd hp hn hm hl)

end BeyondBox.FibreFamily
