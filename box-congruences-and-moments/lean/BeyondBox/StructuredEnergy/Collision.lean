module

public import BeyondBox.StructuredEnergy.Base

/-!
# Fibre counting and Cauchy--Schwarz for arbitrary finite maps
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

variable {ι κ α : Type*}

@[simp] theorem mem_fibre [DecidableEq κ] {S : Finset ι} {f : ι → κ} {t : κ} {x : ι} :
    x ∈ fibre S f t ↔ x ∈ S ∧ f x = t := mem_filter

@[simp] theorem mem_collisions [DecidableEq κ] {S : Finset ι} {f : ι → κ} {x : ι × ι} :
    x ∈ collisions S f ↔ (x.1 ∈ S ∧ x.2 ∈ S) ∧ f x.1 = f x.2 := by
  simp [collisions]

theorem collisions_eq_sum [DecidableEq κ] {S : Finset ι} {f : ι → κ} {T : Finset κ}
    (hf : ∀ x ∈ S, f x ∈ T) :
    (collisions S f).card = ∑ t ∈ T, (fibre S f t).card ^ 2 := by
  have h : ∀ x ∈ collisions S f, f x.1 ∈ T := fun x hx => hf x.1 (mem_collisions.mp hx).1.1
  rw [card_eq_sum_card_fiberwise (s := collisions S f) (f := fun x : ι × ι => f x.1) (t := T) h]
  apply sum_congr rfl
  intro t _
  rw [sq, ← card_product]
  apply congrArg Finset.card
  ext x
  simp only [mem_filter, mem_collisions, mem_product, mem_fibre]
  grind

theorem collisions_cauchy [DecidableEq κ] (S : Finset ι) (f : ι → κ) :
    S.card ^ 2 ≤ (S.image f).card * (collisions S f).card := by
  have h : ∀ x ∈ S, f x ∈ S.image f := fun _ => mem_image_of_mem _
  rw [collisions_eq_sum h]
  calc
    _ = (∑ t ∈ S.image f, (fibre S f t).card) ^ 2 := by
      exact congrArg (· ^ 2) (card_eq_sum_card_fiberwise (f := f) (t := S.image f) h)
    _ ≤ _ := by simpa using
      sum_mul_sq_le_sq_mul_sq (R := ℕ) (S.image f) 1 (fun t => (fibre S f t).card)

theorem collision_rows [DecidableEq α] [DecidableEq κ] (A : Finset ι) (B : Finset κ) (f : ι → κ → α) :
    (collisions (A ×ˢ B) (fun w => f w.1 w.2)).card =
      ∑ y ∈ B, ∑ z ∈ B, ((A ×ˢ A).filter fun w => f w.1 y = f w.2 z).card := by
  let S := collisions (A ×ˢ B) (fun w => f w.1 w.2)
  let g : (ι × κ) × ι × κ → κ × κ := fun w => (w.1.2, w.2.2)
  have h : ∀ x ∈ S, g x ∈ B ×ˢ B := by
    simp only [S, g, mem_collisions, mem_product]
    exact fun _ hx => ⟨hx.1.1.2, hx.1.2.2⟩
  rw [card_eq_sum_card_fiberwise (f := g) (t := B ×ˢ B) h, sum_product]
  refine sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
  refine card_bij (fun w _ => (w.1.1, w.2.1)) ?_ ?_ ?_
  · intro w hw
    simp only [S, g, mem_filter, mem_collisions, mem_product, Prod.mk.injEq] at hw ⊢
    grind
  · rintro ⟨⟨x,a⟩,⟨x',a'⟩⟩ hx ⟨⟨v,b⟩,⟨v',b'⟩⟩ hv he
    simp only [mem_filter, g, Prod.mk.injEq] at hx hv he ⊢
    grind
  · rintro ⟨x,x'⟩ hx
    exact ⟨((x,y),x',z), by
      simpa [S, g, hy, hz] using hx, rfl⟩

/-- Transport a bounded fibre map through the domain. -/
theorem collisions_domain [Fintype α] [DecidableEq α] [DecidableEq κ]
    {S : Finset ι} {T : Finset κ} {b : ℕ} {h : ι → κ}
    (hh : ∀ x ∈ S, h x ∈ T) (hb : ∀ t, (fibre S h t).card ≤ b) (f : κ → α) :
    (collisions S (fun x => f (h x))).card ≤ b ^ 2 * (collisions T f).card := by
  rw [collisions_eq_sum (T := univ) (fun _ _ => mem_univ _),
    collisions_eq_sum (T := univ) (fun _ _ => mem_univ _), mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  apply card_le_mul_card_image_of_maps_to (f := h)
  · intro x hx
    exact mem_fibre.mpr ⟨hh x (mem_fibre.mp hx).1, (mem_fibre.mp hx).2⟩
  · intro t _
    apply le_trans _ (hb t)
    exact card_le_card fun x hx =>
      mem_fibre.mpr ⟨(mem_fibre.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩

/-- Composing the values with a bounded fibre map costs only one fibre factor. -/
theorem collisions_values [Fintype κ] [DecidableEq κ] {b : ℕ} (S : Finset ι) (f : ι → κ)
    (g : κ → κ) (hb : ∀ t, (fibre univ g t).card ≤ b) :
    (collisions S (fun x => g (f x))).card ≤ b * (collisions S f).card := by
  let r := fun t => (fibre S f t).card
  rw [collisions_eq_sum (T := univ) (fun _ _ => mem_univ _),
    collisions_eq_sum (T := univ) (fun _ _ => mem_univ _)]
  have hs : (∑ z, ∑ t ∈ fibre univ g z, r t ^ 2) = ∑ t, r t ^ 2 :=
    sum_fiberwise univ g (fun t => r t ^ 2)
  change _ ≤ b * ∑ t, r t ^ 2
  rw [← hs, mul_sum]
  refine sum_le_sum fun z _ => ?_
  have he : (fibre S (fun x => g (f x)) z).card = ∑ t ∈ fibre univ g z, r t := by
    unfold r fibre
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  rw [he]
  apply le_trans _ (Nat.mul_le_mul_right _ (hb z))
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) (fibre univ g z) 1 r

end BeyondBox.StructuredEnergy
