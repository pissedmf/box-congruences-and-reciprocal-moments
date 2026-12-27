module

public import BeyondBox.GranvilleTwists.Distinct
public import BeyondBox.GranvilleTwists.Bounds
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq

/-!
# Signed squarefree labels and absolute discriminants
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.GranvilleTwists

/-- The absolute discriminant formula on nontrivial signed squarefree
labels. Its extension to all integers is convenient for the finite
exception bookkeeping. -/
def discrim (d : ℤ) : ℕ := if d ≡ 1 [ZMOD 4] then d.natAbs else 4*d.natAbs

def boundedBy (X : ℝ) (d : ℤ) : Prop := (discrim d : ℝ) ≤ X

def fields (U : Set ℤ) (X : ℝ) : ℝ :=
  (({d | d ∈ U ∧ boundedBy X d} : Set ℤ).ncard : ℝ)

theorem le_discrim (d : ℤ) : d.natAbs ≤ discrim d := by
  unfold discrim
  split <;> omega

theorem discrim_pos {d : ℤ} (hd : d ≠ 0) : 0 < discrim d :=
  (Int.natAbs_pos.mpr hd).trans_le (le_discrim d)

theorem finite_abs (X : ℝ) : {d : ℤ | (d.natAbs:ℝ) ≤ X}.Finite := by
  let n := (⌊X⌋₊ : ℤ)
  refine (Icc (-n) n).finite_toSet.subset ?_
  intro d hd
  have h : (d.natAbs : ℤ) ≤ n := by
    exact Int.ofNat_le.mpr (Nat.le_floor (show (d.natAbs:ℝ) ≤ X from hd))
  exact mem_Icc.mpr (abs_le.mp (by simpa using h))

theorem finite_fields (U : Set ℤ) (X : ℝ) : {d | d ∈ U ∧ boundedBy X d}.Finite := by
  refine (finite_abs X).subset ?_
  intro d h
  exact (Nat.cast_le.mpr (le_discrim d)).trans h.2

/-- The split of the *distinct* labels. The second summand must be
evaluated at `X/4`. -/
theorem fields_split (U : Set ℤ) (X : ℝ) :
    fields U X = count (· ∈ U) (fun d ↦ d ≡ 1 [ZMOD 4]) X +
      count (· ∈ U) (fun d ↦ ¬ d ≡ 1 [ZMOD 4]) (X/4) := by
  let s := {d : ℤ | d ∈ U ∧ d ≡ 1 [ZMOD 4] ∧ (d.natAbs:ℝ) ≤ X}
  let t := {d : ℤ | d ∈ U ∧ ¬ d ≡ 1 [ZMOD 4] ∧ (d.natAbs:ℝ) ≤ X/4}
  have hs : s.Finite := (finite_abs _).subset fun _ h ↦ h.2.2
  have ht : t.Finite := (finite_abs _).subset fun _ h ↦ h.2.2
  have hd : Disjoint s t := Set.disjoint_left.mpr fun _ hx hy ↦ hy.2.1 hx.2.1
  have he : {d | d ∈ U ∧ boundedBy X d} = s ∪ t := by
    ext d
    by_cases h : d ≡ 1 [ZMOD 4]
    · simp [s,t,boundedBy,discrim,h]
    · simp [s,t,boundedBy,discrim,h,le_div_iff₀ (show (0:ℝ) < 4 by norm_num),mul_comm]
  rw [fields,he,Set.ncard_union_eq hd hs ht,Nat.cast_add]
  rfl

theorem fields_union_le {U V E : Set ℤ} (h : U ⊆ V ∪ E) (X : ℝ) :
    fields U X ≤ fields V X + fields E X := by
  have hs : {d | d ∈ U ∧ boundedBy X d} ⊆
      {d | d ∈ V ∧ boundedBy X d} ∪ {d | d ∈ E ∧ boundedBy X d} := by
    intro d hd
    rcases h hd.1 with hv | he
    · exact Or.inl ⟨hv,hd.2⟩
    · exact Or.inr ⟨he,hd.2⟩
  unfold fields
  exact_mod_cast (Set.ncard_le_ncard hs ((finite_fields V X).union (finite_fields E X))).trans
    (Set.ncard_union_le _ _)

theorem fields_upper {U : Set ℤ} (h : CountBound logRate boundedBy U) :
    ∃ r : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → fields U X ≤ C * (1+Real.log X)^r := by
  obtain ⟨r,C,hC,h⟩ := h
  refine ⟨r,C,hC,fun X hX ↦ ?_⟩
  rw [fields,Set.ncard_eq_toFinset_card _ (finite_fields U X)]
  exact h X hX _ fun _ hx ↦ (finite_fields U X).mem_toFinset.mp hx

variable {A : Type*}

/-- Distinct fields are counted by their labels. This only decreases
the upper bound for pairs of conjugate points. -/
theorem labels_bound {U : Set A} (D : A → ℤ)
    (h : CountBound logRate (fun X x ↦ boundedBy X (D x)) U) :
    CountBound logRate boundedBy (D '' U) := by
  obtain ⟨r,C,hC,h⟩ := h
  refine ⟨r,C,hC,?_⟩
  intro X hX S hS
  have hl (d : ↥S) : ∃ x ∈ U, D x = d.val := (hS d.val d.property).1
  let e (d : ↥S) := (hl d).choose
  have he (d : ↥S) : D (e d) = d.val := (hl d).choose_spec.2
  have hinj : Function.Injective e := by
    intro d d' eq
    exact Subtype.ext (by rw [← he, ← he, eq])
  have ht : ∀ x ∈ S.attach.image e, x ∈ U ∧ boundedBy X (D x) := by
    intro x hx
    obtain ⟨d, -, rfl⟩ := mem_image.mp hx
    exact ⟨(hl d).choose_spec.1, by rw [he]; exact (hS _ d.property).2⟩
  simpa only [card_image_of_injective _ hinj, card_attach] using h X hX _ ht

end BeyondBox.GranvilleTwists
