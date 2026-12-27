module

public import BeyondBox.TwistKummer.Support

/-!
# Two simultaneous signs per affine parameter
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistKummer

open BeyondBox.GranvilleTwists

variable {E I : Type*} [AddCommGroup E] [Fintype I] {e : Evaluation E} {f : ℚ → ℚ}

namespace Cover

variable (C : Cover e f I)

def Encodes (p : Points f I) (u : ℚ × Bool) : Prop :=
  ∃ v ∈ C.chart, C.model.At u.1 v ∧ p.d = kernel v.F ∧ p.x = v.x ∧
    p.y = v.y (if u.2 then v.root else -v.root)

theorem unique {p q : Points f I} {u : ℚ × Bool}
    (hp : C.Encodes p u) (hq : C.Encodes q u) : p = q := by
  obtain ⟨v, _, hv, hd, hx, hy⟩ := hp
  obtain ⟨w, _, hw, hd', hx', hy'⟩ := hq
  obtain rfl := C.model.unique hv hw
  exact Points.ext (hd.trans hd'.symm) (hx.trans hx'.symm) (hy.trans hy'.symm)

/-- Any parameter superset may be used, including the uncut slack
count. If a point is represented repeatedly a single encoding suffices. -/
theorem card_le_twice (R : Finset (Points f I)) (V : Finset ℚ)
    (h : ∀ p ∈ R, ∀ t : ℚ, C.model.binary.value t.num t.den ≠ 0 →
      p.d = kernel (C.model.binary.value t.num t.den) → t ∈ V) :
    (R.filter C.Specializes).card ≤ 2 * V.card := by
  let s := R.filter C.Specializes
  let w := V ×ˢ (univ : Finset Bool)
  have hw (p : ↥s) : ∃ u ∈ w, C.Encodes p.val u := by
    obtain ⟨hp, v, hv, hd, hx, hy⟩ := mem_filter.mp p.property
    obtain ⟨t, ht⟩ := C.regular.1 v hv
    have hmem := h p.val hp t (ht.1 ▸ v.nz) (ht.1 ▸ hd)
    rcases hy with hy | hy
    · exact ⟨(t, true), mem_product.mpr ⟨hmem, mem_univ _⟩, v, hv, ht, hd, hx, hy⟩
    · exact ⟨(t, false), mem_product.mpr ⟨hmem, mem_univ _⟩, v, hv, ht, hd, hx, hy⟩
  have hu : s.attach.card ≤ w.card := by
    refine card_le_card_of_injOn (fun p : ↥s ↦ (hw p).choose)
      (fun p _ ↦ (hw p).choose_spec.1) ?_
    intro p _ q _ he
    change (hw p).choose = (hw q).choose at he
    have hq := (hw q).choose_spec.2
    rw [← he] at hq
    exact Subtype.ext (C.unique (hw p).choose_spec.2 hq)
  rw [card_attach] at hu
  refine hu.trans_eq ?_
  unfold w
  rw [card_product, card_univ, Fintype.card_bool, mul_comm]

end Cover

end BeyondBox.TwistKummer
