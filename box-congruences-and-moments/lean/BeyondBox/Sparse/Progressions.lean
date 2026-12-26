module

public import BeyondBox.Cut.Conclusion

/-!
# Passing between progressions and bounded-doubling sets

The only structural input here is a containing proper progression of
controlled rank and size. A sum-fibre argument controls its intersections
with all flats simultaneously without asking the subset to have a uniform
distribution in each coset.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Pointwise Classical

namespace BeyondBox

variable {W ι α : Type*} [AddCommGroup W] [DecidableEq W]
  [Fintype ι] [DecidableEq ι]

theorem image_doubling (h : Widths ι) (a : (ι → ℤ) →+ W) (b : W) :
    let P := h.grid.image (fun x => a x + b)
    (P + P).card ≤ 2 ^ Fintype.card ι * P.card := by
  intro P
  obtain ⟨C,hc,hs⟩ := h.cover_double
  have he : P + P ⊆ C.image (fun x => a x + b) + P := by
    intro w hw
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨c,hc',hz⟩ := hc _ (h.sum_in_double hx hy)
    exact mem_add.mpr ⟨_, mem_image_of_mem _ hc', _, mem_image_of_mem _ hz,
      by simp only [map_sub, map_add]; abel⟩
  exact (card_le_card he).trans (card_add_le.trans (Nat.mul_le_mul_right _
    (card_image_le.trans hs)))

variable [Finite W]

omit [DecidableEq W] in
theorem phi_image (A : Finset α) [DecidableEq W] (f : α → W)
    (hi : Set.InjOn f A) (t : ℝ) :
    phi (A.image f) id t = phi A f t := by
  have h (T : AddSubgroup W) (b : W) :
      (slice (A.image f) id T b).card = (slice A f T b).card := by
    unfold slice
    rw [filter_image]
    exact card_image_iff.mpr (hi.mono (filter_subset _ _))
  apply le_antisymm
  · obtain ⟨T,b,he⟩ := phi_attained (A.image f) id t
    rw [he, h]
    exact slice_le _ _ _ _ _
  · obtain ⟨T,b,he⟩ := phi_attained A f t
    rw [he, ← h]
    exact slice_le _ _ _ _ _

theorem sum_slice (A P : Finset W) (T : AddSubgroup W) (b : W) (t : ℝ) :
    (A.card : ℝ) * (slice P id T b).card ≤
      (A + P).card * (phi A id t * Lattice.charge T t) := by
  rw [← Nat.cast_mul, ← card_product]
  refine count_by_targets _ (fun z => z.1 + z.2) (A + P) ?_
    (mul_nonneg (phi_nonneg _ _ _) (Lattice.charge_pos _ _).le) ?_
  · intro x hx
    obtain ⟨hu,hv⟩ := mem_product.mp hx
    exact add_mem_add hu (mem_slice.mp hv).1
  · intro y _
    have hsub : ∀ z ∈ A ×ˢ slice P id T b, z.1 + z.2 = y → z.1 ∈ slice A id T (y-b) := by
      rintro ⟨u,v⟩ hz rfl
      obtain ⟨hu,hv⟩ := mem_product.mp hz
      refine mem_slice.mpr ⟨hu, ?_⟩
      change u - (u+v-b) ∈ T
      rw [show u - (u+v-b) = -(v-b) by abel]
      exact T.neg_mem (mem_slice.mp hv).2
    refine le_trans ?_ ((div_le_iff₀ (Lattice.charge_pos T t)).mp (slice_le A id t T (y-b)))
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · exact fun z hz => hsub z (mem_filter.mp hz).1 (mem_filter.mp hz).2
    · intro x hx z hz he
      have hxy := (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
      rw [he] at hxy
      exact Prod.ext he (add_left_cancel hxy)

theorem phi_container {A P : Finset W} (ha : A.Nonempty) {K : ℝ}
    (hk : ((A + P).card : ℝ) ≤ K * A.card) (t : ℝ) :
    phi P id t ≤ K * phi A id t := by
  obtain ⟨T,b,he⟩ := phi_attained P id t
  rw [he, div_le_iff₀ (Lattice.charge_pos _ _)]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr ha.card_pos)
  refine (sum_slice A P T b t).trans ?_
  refine (mul_le_mul_of_nonneg_right hk
    (mul_nonneg (phi_nonneg _ _ _) (Lattice.charge_pos _ _).le)).trans_eq ?_
  ring

/-- The conclusion needed from a Green--Ruzsa container. -/
theorem progression_transfer (h : Widths ι) (a : (ι → ℤ) →+ W) (b : W)
    (hi : Set.InjOn (fun x => a x + b) h.grid) {A : Finset W} (ha : A.Nonempty)
    (hs : A ⊆ h.grid.image (fun x => a x + b)) {C : ℝ}
    (hc : (h.grid.card : ℝ) ≤ C * A.card) (t : ℝ) :
    phi h.grid a t ≤ (Cut.overhead (Fintype.card ι) * C) * phi A id t := by
  let P := h.grid.image (fun x => a x + b)
  have he : phi P id t = phi h.grid a t :=
    (phi_image _ _ hi t).trans (phi_translate _ _ _ _)
  rw [← he]
  apply phi_container ha
  have hle : (A + P).card ≤ 2 ^ Fintype.card ι * P.card :=
    (card_le_card (add_subset_add hs Subset.rfl)).trans (image_doubling h a b)
  have hle' : ((A + P).card : ℝ) ≤ Cut.overhead (Fintype.card ι) * P.card := by
    unfold Cut.overhead
    exact_mod_cast hle
  have hp : P.card = h.grid.card := card_image_iff.mpr hi
  rw [hp] at hle'
  rw [mul_assoc]
  exact hle'.trans (mul_le_mul_of_nonneg_left hc (zero_le_one.trans (Cut.one_le_overhead _)))

end BeyondBox
