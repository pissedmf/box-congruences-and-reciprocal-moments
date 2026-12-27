module

public import BeyondBox.TwistKummer.Sparse
public import Mathlib.Tactic.FieldSimp

/-!
# Passing from finitely many fixed charts to support with a moving cutoff
-/

@[expose] public section

noncomputable section

open Finset Filter Asymptotics Real
open scoped Classical

namespace BeyondBox.TwistKummer

variable {V D T J : Type*} {read : V → D} {allow : ℝ → V → Prop}
  {ρ : ℝ} {valid : V → Prop} {target : T → V → Prop} {U W : Set V}

/-- The set of permitted labels in a region is covered by finitely many
fixed charts and an exceptional set whose image satisfies a power bound. -/
def Captured (read : V → D) (allow : ℝ → V → Prop) (ρ : ℝ)
    (valid : V → Prop) (target : T → V → Prop) (U : Set V) : Prop :=
  ∃ S : Finset T, ∃ E : Set V, Sparse read allow ρ E ∧
    ∀ p ∈ U, valid p → p ∈ E ∨ ∃ t ∈ S, target t p

namespace Captured

theorem cost (h : Sparse read allow ρ U) : Captured read allow ρ valid target U :=
  ⟨∅, U, h, fun _ hp _ ↦ Or.inl hp⟩

theorem mono (h : Captured read allow ρ valid target U) (hi : W ⊆ U) :
    Captured read allow ρ valid target W := by
  obtain ⟨S, E, he, hs⟩ := h
  exact ⟨S, E, he, fun _ hp ↦ hs _ (hi hp)⟩

theorem union (h : Captured read allow ρ valid target U)
    (h' : Captured read allow ρ valid target W) :
    Captured read allow ρ valid target (U ∪ W) := by
  obtain ⟨S, E, he, hs⟩ := h
  obtain ⟨R, F, hf, hr⟩ := h'
  refine ⟨S ∪ R, E ∪ F, he.union hf, ?_⟩
  intro p hp hv
  rcases hp with hp | hp
  · rcases hs p hp hv with h | ⟨t, ht, ht'⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨t, mem_union_left _ ht, ht'⟩
  · rcases hr p hp hv with h | ⟨t, ht, ht'⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨t, mem_union_right _ ht, ht'⟩

theorem family {s : Finset J} {L : J → Set V}
    (h : ∀ j ∈ s, Captured read allow ρ valid target (L j)) :
    Captured read allow ρ valid target {p | ∃ j ∈ s, p ∈ L j} := by
  induction s using Finset.induction_on with
  | empty =>
    apply cost
    simpa using (Sparse.empty (read := read) (allow := allow) (ρ := ρ))
  | @insert j s _ ih =>
    have hrest := ih fun k hk ↦ h k (mem_insert_of_mem hk)
    apply ((h j (mem_insert_self _ _)).union hrest).mono
    rintro p ⟨k, hk, ht⟩
    rcases mem_insert.mp hk with rfl | h'
    · exact Or.inl ht
    · exact Or.inr ⟨k, h', ht⟩

/-- The chart test is imposed on the original family, hence preserves
every height test, sign restriction and other cutoff used in defining R. -/
theorem supported (h : ∀ η : ℝ, 0 < η → Captured read allow η valid target Set.univ)
    {R : ℝ → Finset V} {A C : ℝ} (ha : 0 < A) (hc : 0 ≤ C)
    (hR : ∀ᶠ X in atTop, ∀ p ∈ R X, valid p ∧ allow (A * log X + C) p) :
    Supported (fun X ↦ (R X).image read)
      (fun t X ↦ ((R X).filter (target t)).image read) := by
  intro ξ hξ
  obtain ⟨S, E, ⟨K, hk, hb⟩, he⟩ := h (ξ/A) (div_pos hξ ha)
  refine ⟨S, IsBigO.of_bound (K * exp (ξ/A*C)) ?_⟩
  filter_upwards [hR, eventually_ge_atTop 1] with X hX hx
  let u := (R X).filter (· ∈ E)
  have hi : (R X).image read \ S.biUnion (fun t ↦ ((R X).filter (target t)).image read)
      ⊆ u.image read := by
    intro d hd
    obtain ⟨hmem, hnot⟩ := mem_sdiff.mp hd
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hmem
    rcases he p (Set.mem_univ p) (hX p hp).1 with h | ⟨t, ht, h⟩
    · exact mem_image_of_mem _ (mem_filter.mpr ⟨hp, h⟩)
    · exact (hnot (mem_biUnion.mpr
        ⟨t, ht, mem_image_of_mem _ (mem_filter.mpr ⟨hp, h⟩)⟩)).elim
  have hxp : 0 < X := zero_lt_one.trans_le hx
  have hl := Real.log_nonneg hx
  have hb' := hb (A * log X + C) (by positivity) u (fun p hp ↦
    ⟨(mem_filter.mp hp).2, (hX p (mem_filter.mp hp).1).2⟩)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_pos (Real.rpow_pos_of_pos hxp _)]
  refine ((Nat.cast_le.mpr (card_le_card hi)).trans hb').trans_eq ?_
  rw [mul_assoc, Real.rpow_def_of_pos hxp, ← exp_add]
  apply congrArg (K * ·)
  apply congrArg exp
  field_simp
  ring

end Captured

end BeyondBox.TwistKummer
