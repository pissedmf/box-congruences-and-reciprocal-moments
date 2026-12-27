module

public import BeyondBox.SparseApplications.Repeated
public import BeyondBox.SparseApplications.Transfer

/-!
# Measured comparison on the copied layout from the height inputs
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse BeyondBox.Height BeyondBox.BaseCase BeyondBox.Curves
open scoped Classical

namespace BeyondBox.SparseApplications

open BoxMoments.Geometry

namespace Weighted

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {W : J → Type*} [∀ j, Fintype (W j)] {D : J → Type*}
  [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  {Λ : Finset (J → ℕ)} {d e : ℕ} {K ε : ℝ} {pairs : Datum → Prop}

theorem copy_degree (e : ℕ) (hw : Path.Window Λ) (hd : Degree Λ d) :
    Degree (copies (Fin e) Λ) d := by
  refine ⟨hd.1,?_,(copy_window hw).axes⟩
  intro f hf
  obtain ⟨r,_,hr⟩ := mem_biUnion.mp hf
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hr
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem r (mem_univ _)]
  · simpa [place] using hd.2.1 g hg
  intro s _ h
  simp [place,h]

theorem digits_from_height (L : Layout ι W Λ) (hw : Path.Window Λ) (hd : Degree Λ d)
    (hV : Truncated pairs)
    (hm : (layout (Fin e) L).Realizations pairs (repeatBlock (Fin e) D) d)
    (he : 0 < ε) : DigitInput L D e ε := by
  obtain ⟨k,A,_,h⟩ := ArithmeticChart.measured (layout (Fin e) L) hV hm
    (copy_degree e hw hd) (presents _) he
  exact ⟨k,A,h⟩

theorem sets_from_height (L : Layout ι W Λ) (hw : Path.Window Λ) (hd : Degree Λ d)
    (hV : Truncated pairs)
    (hm : (layout (Fin e) L).Realizations pairs (repeatBlock (Fin e) D) d)
    (he : 0 < ε) {C : Fin e × J → ℝ} (hc : ∀ i, 0 ≤ C i)
    (h : ProgressionCover (repeatBlock (Fin e) D) (repeatBlock (Fin e) W) C K) :
    SetInput L e K ε :=
  transfer he hc h (ArithmeticChart.measured (layout (Fin e) L) hV hm
    (copy_degree e hw hd) (presents _) he)

end Weighted

end BeyondBox.SparseApplications
