module

public import BeyondBox.FibreFamily.Generic
public import BeyondBox.FibreFamily.Select
public import BeyondBox.FibreFamily.Component

/-!
# An excessive low projection supplies a completed finite branch
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {A : Subfield K}
  {r : K} {m b d N : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m} {δ : ℝ}

namespace Contact

variable (C : Contact R γ d b)

def early (i : Slot m) : Prop := C.l ≤ i.2.val ∧ i.2.val * R.den ≤ (C.motion i.1).cap

def dimension (k : Type) [Field k] [Algebra k D.Res] :=
  coordinateRank k (D.red ∘ C.table)

def projected (k : Type) [Field k] [Algebra k D.Res] :=
  coordinateRank k (fun i : {i // C.early i} => D.red (C.table i))

end Contact

/-- The residual input at the geometric step. The profile compares the
generic table with a polynomial ring of dimension equal to that of the
chosen special component. Its coefficient bound is ordinary Bezout. -/
structure Special (C : Contact R γ d b) where
  k : Type
  [field : Field k]
  [coeff : Algebra k K]
  [residue : Algebra k D.Res]
  constants : D.Constants (algebraMap k K)
  compatible : constants.reduce = algebraMap k D.Res
  ground : ∀ a, algebraMap k K a ∈ A
  profile : Projection.profile k r D C.table (C.dimension k) (d^(4*m+2))
  completion : DenseAt D A (Projection.table k r D C.table)

attribute [instance] Special.field Special.coeff Special.residue

namespace Special

variable {C : Contact R γ d b} (T : Special C)

theorem component (hm : 8*m ≤ C.projected T.k * N) :
    ∃ W : Component C N, C.projected T.k ≤ (C.low W.choice).card := by
  obtain ⟨f,hf,hl⟩ := select T.k (D.red ∘ C.table) C.early
  have eq : C.low f = univ.filter (fun i => C.early (f i)) := by
    exact filter_congr fun _ _ => Iff.rfl
  have hl' : C.projected T.k ≤ (C.low f).card := by rw [eq]; exact hl
  have hi : IndependentLifts T.k D (C.table ∘ f) :=
    ⟨T.constants,T.compatible,hf⟩
  refine ⟨{
    k := T.k
    ground := T.ground
    n := C.dimension T.k
    choice := f
    independent := hi
    many := hm.trans (Nat.mul_le_mul_right N hl')
    generic := Projection.growth_of_profile f hi R.value R.step_pos T.profile
    completion := T.completion },hl'⟩

theorem large_block (hδ : 8 ≤ δ*N) (h : δ*m < C.projected T.k) :
    ∃ j, ∃ B : Branch (C.motion j) d N, δ*m < 2 * (B.low.card:ℝ) := by
  have he : (8:ℝ)*m ≤ C.projected T.k * (N:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg N)]
  have ht : 8*m ≤ C.projected T.k * N := by exact_mod_cast he
  obtain ⟨W,hw⟩ := T.component ht
  obtain ⟨j,hj⟩ := choose_block (C.low W.choice) (fun i => (W.choice i).1)
  obtain ⟨B,hB⟩ := W.precise_branch j hj
  refine ⟨j,B,h.trans_le ?_⟩
  rw [hB]
  exact_mod_cast hw.trans hj

end Special

end BeyondBox.FibreFamily
