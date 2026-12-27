module

public import BeyondBox.SupportModels.Base
public import BoxMoments.Pullbacks.Principal

/-!
# Restricting just the combined ideal to a test curve
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

namespace Restrict

open Poles Pullbacks

variable {k F I : Type*} [Field k] [Field F] [Algebra k F] {r N : ℕ}

theorem sum_coe (m : Fin r → ℤ) :
    ↑(∑ j, m j) = ∑ j, (m j : WithTop ℤ) := by
  suffices h : ∀ t : Finset (Fin r), ↑(∑ j ∈ t, m j) = ∑ j ∈ t, (m j : WithTop ℤ) from h _
  intro t
  induction t using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,WithTop.coe_zero]
  | @insert i t hi ih => rw [sum_insert hi,sum_insert hi,WithTop.coe_add,ih]

def weight (N : ℕ) (s : ℤ) (f : Fin r → I → WithTop ℤ)
    (w : Fin N → Fin r → I) :=
  ∑ i, ((s:WithTop ℤ) + ∑ j, f j (w i j))

def generators (N : ℕ) (d s : ℤ) (f : Fin r → I → WithTop ℤ) :
    Option (Fin N → Fin r → I) → WithTop ℤ
  | none => d
  | some w => weight N s f w

theorem to_sum (s : ℤ) (m : Fin r → ℤ) :
    (↑((N:ℤ) * (s + ∑ j, m j)) : WithTop ℤ) =
      ∑ _ : Fin N, ((s:WithTop ℤ) + ∑ j, (m j : WithTop ℤ)) := by
  rw [sum_const,card_univ,Fintype.card_fin,← nsmul_eq_mul,WithTop.coe_nsmul,
    WithTop.coe_add,sum_coe]

/-- We only use principalization of F and of the sum with the powered
witness ideal. Individual witness ideals can still have base points. -/
theorem minimum {d s h : ℤ} {P : Place k F} (T : P.Parameter)
    {f : Fin r → I → WithTop ℤ} (m : Fin r → ℤ)
    (hl : ∀ j i, ↑(m j) ≤ f j i) (he : ∀ j, ∃ i, f j i = ↑(m j))
    (A : Principal P (generators N d s f) h) :
    h = min d ((N:ℤ) * (s + ∑ j, m j)) := by
  choose x hx using he
  apply le_antisymm
  · refine le_min (WithTop.coe_le_coe.mp (A.lower none)) ?_
    have hw := A.lower (some (fun _ => x))
    simp only [generators,weight,hx] at hw
    exact WithTop.coe_le_coe.mp (hw.trans_eq (to_sum s m).symm)
  obtain ⟨w,hw⟩ := A.attained T
  cases w with
  | none => exact min_le_of_left_le (WithTop.coe_injective hw).le
  | some w =>
    apply min_le_of_right_le
    apply WithTop.coe_le_coe.mp
    rw [← hw,to_sum]
    exact sum_le_sum fun i _ => add_le_add_right (sum_le_sum fun j _ => hl j (w i j)) _

end Restrict

end BeyondBox.SupportModels
