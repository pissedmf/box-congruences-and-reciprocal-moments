module

public import BeyondBox.MomentGeometry.Small
public import BeyondBox.BaseCase.Endpoint

/-!
# The small-range premises from the realized A06 comparison
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Geometry BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.MomentGeometry

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}
  {k : Fin t → ℕ} {C₀ ε : ℝ} {pairs : Datum → Prop}

namespace Arithmetic

/-- No arithmetic or geometric point count is required in this package.
The geometric realization ranges over the strict rational net. -/
def SparseModels (pairs : Datum → Prop) (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : Fin t → ℕ) (C₀ : ℝ) :=
  let m := univ.sup k
  let Λ := Grid.simplex ι m
  ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧ Packing ι k C₀ r C ∧
    ∀ h : Path.Window Λ, (BaseCase.single h).Realizations pairs (DigitsOf ι r) m ∧
      Nonempty ((BaseCase.single h).chart.Arithmetic (DigitsOf ι r))

theorem sparse_models (hk : ∀ j, 0 < k j) (ht : 0 < t)
    (V : Truncated pairs) (m : SparseModels pairs ι k C₀) :
    SmallCase ι k C₀ := by
  obtain ⟨r,C,hC,hp,hm⟩ := m
  have h := bound_max ht hk
  let w : Path.Window (Grid.simplex ι (univ.sup k)) := Grid.simplex_window h
  obtain ⟨hg,⟨a⟩⟩ := hm w
  exact ⟨r,C,hC,hp,fun _ he => (BaseCase.single w).measured V hg a
    (degree h) (BaseCase.presents_scalar w) he⟩

end Arithmetic

def SmallModels (pairs : Datum → Prop) (k : Fin t → ℕ) (C₀ : ℝ) :=
  ∀ I : Finset (Fin (∑ j, k j)), I.Nonempty → Arithmetic.SparseModels pairs I k C₀

theorem SmallModels.input (hk : ∀ j, 0 < k j) (ht : 0 < t)
    (V : Truncated pairs) (m : SmallModels pairs k C₀) : SmallInput k C₀ :=
  fun I h => Arithmetic.sparse_models hk ht V (m I h)

end BeyondBox.MomentGeometry
