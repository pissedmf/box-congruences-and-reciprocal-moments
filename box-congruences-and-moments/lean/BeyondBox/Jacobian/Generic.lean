module

public import BeyondBox.Jacobian.Partial
public import BeyondBox.Jacobian.Identity

/-!
# The generic tuple in characteristic zero

The ambient field is arbitrary. The coefficients need only belong
to a subfield over which the starting tuple is independent.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Jacobian

variable {ι K L : Type*} [Fintype ι] [Field K] [Field L]

/-- Polynomial motion through the tuple with fixed sum of values.
The right hand side is determined by evaluation at zero. -/
def Moves (P : L[X]) (k : ℕ) (u : ι → L) : Prop :=
  ∃ (f : ι → L[X]) (z : L),
    (∀ i, (f i).natDegree ≤ k) ∧
    (∀ i, (f i).eval 0 = u i) ∧ (∑ i, P.comp (f i) = C z) ∧
    ∃ i, (f i).natDegree ≠ 0

theorem generic [CharZero K] [CharZero L] [Algebra K L]
    (hn : 2 ≤ Fintype.card ι) {P : L[X]} (hd : P.natDegree = Fintype.card ι)
    (hc : ∀ n, ∃ x, algebraMap K L x = P.coeff n)
    {u : ι → L} (hu : AlgebraicIndependent K u) (k : ℕ) : ¬ Moves P k u := by
  choose D hD hv using fun j : ι =>
    partials hu (fun i => if i = j then 1 else 0)
  have hD' (j : ι) (n : ℕ) : D j (P.coeff n) = 0 := by
    obtain ⟨x,hx⟩ := hc n
    rw [← hx,hD]
  have hp : (P.natDegree : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rintro ⟨f,z,_,he,h,i,hi⟩
  have he' (i j : ι) : D j ((f i).eval 0) = if i = j then 1 else 0 := by rw [he,hv]
  exact hi (differential hn hd hp D hD' he' h (fun _ h => Nat.cast_ne_zero.mpr h) _)

end BeyondBox.Jacobian
