module

public import BeyondBox.SparseApplications.Higher
public import BeyondBox.SparseApplications.Transfer

/-!
# The common-grid theorem with the height and geometric hypotheses separated
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse BeyondBox.Height BeyondBox.Slicing
open scoped Classical

namespace BeyondBox.SparseApplications

open BoxMoments.Geometry
open scoped Pointwise

namespace Projection

theorem from_height {ι : Type*} [Fintype ι] [Nonempty ι]
    (n m r J q a b : ℕ) (linear : Bool)
    (ha : (m+1)*(m+1)+1 ≤ a) (hab : a ≤ b) {K Z ε : ℝ}
    (hK : 0 ≤ K) (hZ : 1 ≤ Z) (hε : 0 < ε)
    {pairs : Datum → Prop} (hV : Truncated pairs)
    (hs : ∀ C : ℝ, 0 ≤ C → ScalarSource pairs (window (m+1)) C)
    (hc : ∀ C : ℝ, 0 ≤ C →
      ScalarSource pairs (Curves.copies (Fin (m+1)) (window (m+1))) C) :
    ∃ B : ℝ, ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)), A.Nonempty →
      ((A+A).card : ℝ) ≤ K * A.card → (A.card : ℝ)^(m+1) ≤ Z * p →
      ∀ V : Finset (ι → ZMod p), (b < p → Projective V n (m+1) r J q a b linear) →
      ((V.filter (fun x => ∀ i, x i ∈ A)).card : ℝ) ≤
        B * (A.card : ℝ)^power n (m+1) linear ε :=
  higher n m r J q a b linear ha hab hK hZ hε
    (fun C h => scalar_transfer hV (hs C h) (half_pos hε))
    (fun C h => scalar_transfer hV (hc C h) (half_pos hε))

end Projection

end BeyondBox.SparseApplications
