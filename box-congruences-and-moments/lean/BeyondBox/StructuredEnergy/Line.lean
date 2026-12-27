module

public import BeyondBox.StructuredEnergy.Base

/-!
# An affine line costs one initial point and its nonzero differences
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

variable {K : Type*} [Field K] [DecidableEq K] {A B : Finset K}
  {P T : Finset (K × K)} {ℓ : K × K} {a b : K} {e : ℕ} {R : ℝ}

theorem extra_line (hP : P ⊆ A ×ˢ B) (hℓ : ℓ.1 ≠ 0)
    (ht : ∀ w ∈ diff A ×ˢ diff B, w.2 = ℓ.1 * w.1 → w ∈ T) :
    (P.filter (onLine ℓ)).card ≤ 1 + T.card := by
  by_cases h : (P.filter (onLine ℓ)).Nonempty
  · obtain ⟨x,hx⟩ := h
    rw [← card_erase_add_one hx, add_comm]
    apply Nat.add_le_add_left
    refine card_le_card_of_injOn (fun w => (w.1 - x.1, w.2 - x.2)) ?_ ?_
    · intro w hw
      obtain ⟨hne, hw'⟩ := mem_erase.mp hw
      obtain ⟨hwP,hwℓ⟩ := mem_filter.mp hw'
      obtain ⟨hxP,hxℓ⟩ := mem_filter.mp hx
      unfold onLine at hwℓ hxℓ
      have he : w.2 - x.2 = ℓ.1 * (w.1 - x.1) := by
        rw [hwℓ, hxℓ, mul_sub, add_sub_add_right_eq_sub]
      have h₁ : w.1 - x.1 ≠ 0 := by
        intro hz
        have h₂ : w.2 - x.2 = 0 := by rw [he, hz, mul_zero]
        exact hne (Prod.ext (sub_eq_zero.mp hz) (sub_eq_zero.mp h₂))
      have h₂ : w.2 - x.2 ≠ 0 := he.symm ▸ mul_ne_zero hℓ h₁
      obtain ⟨hwA,hwB⟩ := mem_product.mp (hP hwP)
      obtain ⟨hxA,hxB⟩ := mem_product.mp (hP hxP)
      exact ht _ (mem_product.mpr ⟨mem_erase.mpr ⟨h₁, sub_mem_sub hwA hxA⟩,
        mem_erase.mpr ⟨h₂, sub_mem_sub hwB hxB⟩⟩) he
    · intro w _ v _ he
      simp only [Prod.mk.injEq, sub_left_inj] at he
      exact Prod.ext he.1 he.2
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- Number of differences obeying the leading coefficient constraint. -/
def charge (A : Finset K) (e : ℕ) (a b : K) : ℕ :=
  ((diff A ×ˢ diff A).filter fun w => w.1 ^ e * a = w.2 ^ e * b).card

theorem cover_card (hP : P ⊆ A ×ˢ A) (hc : Cover P e a b R) :
    (P.card : ℝ) ≤ R + e + e * (charge A e a b : ℝ) := by
  obtain ⟨S,he,hs,hR⟩ := hc
  let F := fun ℓ => P.filter (onLine ℓ)
  let G := P.filter fun w => ∀ ℓ ∈ S, ¬ onLine ℓ w
  have hsub : P ⊆ G ∪ S.biUnion F := by
    intro w hw
    by_cases hg : ∀ ℓ ∈ S, ¬ onLine ℓ w
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,hg⟩)
    · simp only [not_forall, Classical.not_not] at hg
      obtain ⟨ℓ,hℓ,hon⟩ := hg
      exact mem_union_right _ (mem_biUnion.mpr ⟨ℓ,hℓ,mem_filter.mpr ⟨hw,hon⟩⟩)
  have hT : (S.biUnion F).card ≤ e * (1 + charge A e a b) := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ S, (1 + charge A e a b) := by
        refine sum_le_sum fun ℓ hℓ => extra_line hP (hs ℓ hℓ).1 ?_
        intro w hw hw'
        apply mem_filter.mpr
        refine ⟨hw, ?_⟩
        rw [hw', mul_pow, ← (hs ℓ hℓ).2]
        ring
      _ = S.card * (1 + charge A e a b) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ he
  have hp := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hT _))
  have hp' : (P.card : ℝ) ≤ G.card + (e:ℝ) * (1 + (charge A e a b:ℝ)) := by exact_mod_cast hp
  change (G.card : ℝ) ≤ R at hR
  linarith

end BeyondBox.StructuredEnergy
