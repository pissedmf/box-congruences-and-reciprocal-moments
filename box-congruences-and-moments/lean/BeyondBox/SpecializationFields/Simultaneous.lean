module

public import BeyondBox.SpecializationFields.Cross
public import BeyondBox.SpecializationFields.Specialization

/-!
# The simultaneous comparison for arbitrary reduced branch degrees
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments.Geometry BeyondBox.BranchFactors BeyondBox.FieldParameters
open scoped Classical

namespace BeyondBox.SpecializationFields

variable {τ υ κ ι ι' ν ν' X X' K : Type*}
    [Fintype ι] [Fintype ι'] [Field K] [CharZero K] {m B : ℕ}
    {A : Reduced τ} {A' : Reduced υ} {f : τ → κ} {g : υ → κ} {d : κ → ℕ}
    {Z : Cover A ι m B} {Z' : Cover A' ι' m B}
    {N : Counted f d B} {N' : Counted g d B} {pairs : Datum → Prop}
    {P : Parameters τ ν} {P' : Parameters υ ν'} {L : Local X} {L' : Local X'}
    {G G' : Region (2 * (m : ℝ) / B)}
    {F : SplitForm K A.r} {F' : SplitForm K A'.r}

/-- When the branch degrees agree, put the second form in the same
degree and supply the fixed-cover comparison for inequivalent covers. -/
def EqualBranchInput (A₀ : PrimitiveChart F A.h A.F) (A' : Reduced υ)
    (f : τ → κ) (g : υ → κ) : Prop :=
  ∃ (D : SplitForm K A.r) (B₀ : PrimitiveChart D A'.h A'.F),
    HeathBrown F D ∧ Nonempty (RationalSchemes A₀ B₀ f g (fun _ _ => False))

/-- D03 simultaneous comparison, including both possible orders of unequal
branch degrees. The parameter estimates come from the two sieves. -/
theorem simultaneous (D : BeyondBox.SpecializationFields.SieveData Z N P L G) (D' : BeyondBox.SpecializationFields.SieveData Z' N' P' L' G')
    (hv : Truncated pairs) (M : Models pairs A) (M' : Models pairs A')
    (A₀ : PrimitiveChart F A.h A.F) (A₁ : PrimitiveChart F' A'.h A'.F)
    (ne : A.r = A'.r → EqualBranchInput A₀ A' f g) :
    ∃ η : ℝ, 0 < η ∧ Upper (fun X => (N.fields X ∩ N'.fields X).card) (2 / B - η) := by
  suffices Saving (2 / B) (fun X => (N.fields X ∩ N'.fields X).card) by
    obtain ⟨e,he,h⟩ := this
    exact ⟨2 / B - e,sub_pos.mpr he,by rwa [sub_sub_cancel]⟩
  rcases lt_trichotomy A.r A'.r with h|h|h
  · apply (larger_degree_intersection Z' Z N' N D'.label D.label hv M' M A₁ h).mono
    apply Eventually.of_forall
    intro X
    rw [inter_comm]
  · obtain ⟨F₁,B₀,hb,⟨E⟩⟩ := ne h
    have hr : 3 ≤ A.r := by rw [Z.degree]; exact Z.branch.three_le
    have hp : (0 : ℝ) < B := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) Z.branch.hyperbolic)
    exact ⟨_,div_lt_div_of_pos_right (sub_lt_self _ (saving_pos Z.branch.hyperbolic)) hp,
      equal_degree_intersection Z Z' D.label D'.label (D.estimates hv M).2
        (D'.estimates hv M').2 hr hb E⟩
  exact larger_degree_intersection Z Z' N N' D.label D'.label hv M M' A₀ h

end BeyondBox.SpecializationFields
