module

public import BeyondBox.ProgressionShift.Grid

/-!
# A common energy container and uniform translation estimates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProgressionShift

open scoped Pointwise

variable {p : ℕ}

private theorem common (χ : DirichletCharacter ℂ p)
    {C A D : Finset (ZMod p)} (hA : C ⊆ A) (hD : C ⊆ D) :
    ‖∑ x ∈ A, χ x - ∑ x ∈ D, χ x‖ ≤
      ((A.card : ℝ) - C.card) + ((D.card : ℝ) - C.card) := by
  rw [← sum_sdiff hA, ← sum_sdiff hD, add_sub_add_right_eq_sub]
  apply le_trans (norm_sub_le _ _)
  have hr := add_le_add (norm_sum χ (A \ C)) (norm_sum χ (D \ C))
  rwa [card_sdiff_of_subset hA, card_sdiff_of_subset hD, Nat.cast_sub (card_le_card hA),
    Nat.cast_sub (card_le_card hD)] at hr

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem shift (χ : DirichletCharacter ℂ p) (h : Widths ι) (a : (ι → ℤ) →+ ZMod p)
    (b : ZMod p) (hi : Set.InjOn (fun x => a x + b) h.grid)
    {U : ℕ} (hU : 0 < U) {t : ZMod p} (ht : t ∈ (small h U).grid.image a)
    {u : ℕ} (hu : u ≤ U) :
    let A := h.grid.image (fun x => a x + b)
    ‖∑ x ∈ A, χ x - ∑ x ∈ A, χ (x + u * t)‖ ≤
      (2:ℝ) * Fintype.card ι * (A.card : ℝ) / U := by
  intro A
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  obtain ⟨g,hg,hs,hc⟩ := interior h hU hz hu
  let f := fun x : ZMod p => x + u * a z
  have hf : Function.Injective f := fun _ _ e => add_right_cancel e
  let C := g.grid.image (fun x => f (a x + b))
  have hCA : C ⊆ A := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨_,hs y hy, by
      change a (y + u • z) + b = (a y + b) + u * a z
      rw [map_add, map_nsmul, nsmul_eq_mul, add_right_comm]⟩
  have hCD : C ⊆ A.image f := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_image_of_mem _ (hg hy))
  have he : C.card = g.grid.card := card_image_iff.mpr
    (fun _ hx _ hy e => hi (hg hx) (hg hy) (hf e))
  have hr := common χ hCA hCD
  rw [sum_image hf.injOn, card_image_iff.mpr hf.injOn, he] at hr
  have he' : A.card = h.grid.card := card_image_iff.mpr hi
  refine hr.trans ?_
  rw [he']
  have hu' : (0 : ℝ) < U := by positivity
  field_simp at hc ⊢
  linarith only [hc]

/-- Both the progression and the shift box lie inside two translates of the digit image. -/
theorem container (h : Widths ι) (a : (ι → ℤ) →+ ZMod p)
    (b : ZMod p) (hi : Set.InjOn (fun x => a x + b) h.grid)
    {U : ℕ} (hU : 0 < U) :
    let A := h.grid.image (fun x => a x + b)
    let B := (small h U).grid.image a
    A.Nonempty ∧ B.Nonempty ∧ A.card ≤ B.card * U^(2 * Fintype.card ι) ∧
    ∃ S : Finset (ZMod p), A ⊆ S ∧ B ⊆ S ∧ S.card ≤ 2 * A.card ∧
      (S + S).card ≤ (2 ^ Fintype.card ι * 4) * S.card := by
  intro A B
  let P := h.grid.image a
  let T : Finset (ZMod p) := {0,b}
  let S := P + T
  have hi' : Set.InjOn a h.grid := by
    intro x hx y hy he
    exact hi hx hy (congrArg (· + b) he)
  have he : A.card = h.grid.card := card_image_iff.mpr hi
  have he' : B.card = (small h U).grid.card :=
    card_image_iff.mpr (hi'.mono (small_subset h hU))
  have hc : P.card = A.card := (card_image_iff.mpr hi').trans he.symm
  have ht : T.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have hA : A ⊆ S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact add_mem_add (mem_image_of_mem _ hy) (by simp [T])
  have hB : B ⊆ S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_add.mpr ⟨_,mem_image_of_mem a (small_subset h hU hy),0,by simp [T],add_zero _⟩
  refine ⟨(grid_pos h).image _, (grid_pos _).image _, ?_, S, hA, hB, ?_, ?_⟩
  · rw [he,he']
    exact small_card h hU
  · refine card_add_le.trans ?_
    rw [hc,mul_comm]
    exact Nat.mul_le_mul_right _ ht
  · have hPP : (P + P).card ≤ 2 ^ Fintype.card ι * P.card := by
      simpa [P] using image_doubling h a 0
    have hTT : (T + T).card ≤ 4 := card_add_le.trans (Nat.mul_le_mul ht ht)
    change (P + T + (P + T)).card ≤ _
    rw [add_add_add_comm]
    refine card_add_le.trans ((Nat.mul_le_mul hPP hTT).trans ?_)
    rw [hc, mul_right_comm]
    exact Nat.mul_le_mul_left _ (card_le_card hA)

end BeyondBox.ProgressionShift
