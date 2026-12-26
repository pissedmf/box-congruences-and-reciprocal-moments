module

public import BeyondBox.Geometry.Flats

/-!
# Two count inequalities for the partition argument

Control the number of pairs with a fixed sum by an intersection of
directions. Separately, the cardinality cost of taking a sum of directions
is paid for by the intersection.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox

theorem count_by_images {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β)
    {C : ℝ} (h : ∀ y ∈ A.image f, ((A.filter fun x => f x = y).card : ℝ) ≤ C) :
    (A.card : ℝ) ≤ (A.image f).card * C := by
  conv_lhs => rw [card_eq_sum_card_image f A, Nat.cast_sum]
  simpa only [nsmul_eq_mul] using (sum_le_card_nsmul _ _ _ h)

theorem count_by_targets {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β)
    (B : Finset β) (hb : ∀ x ∈ A, f x ∈ B) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y ∈ B, ((A.filter fun x => f x = y).card : ℝ) ≤ C) :
    (A.card : ℝ) ≤ B.card * C := by
  have he : A.image f ⊆ B := image_subset_iff.mpr hb
  exact (count_by_images A f fun y hy => h y (he hy)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card he)) hC)

namespace Cut

variable {W D : Type*} [AddCommGroup W] [Finite W] [AddCommGroup D]
  {t : ℝ} (G T : AddSubgroup W)

theorem charge_product (ht : 0 ≤ t) :
    Lattice.charge (G ⊔ T) t * Lattice.charge (G ⊓ T) t ≤
      Lattice.charge G t * Lattice.charge T t := by
  have h (z : ↥(G ⊔ T)) : ∃ u : G, ∃ v : T, (u : W) + v = (z : W) := by
    obtain ⟨u,hu,v,hv,h⟩ := AddSubgroup.mem_sup.mp z.property
    exact ⟨⟨u,hu⟩, ⟨v,hv⟩, h⟩
  choose u v huv using h
  let F (z : ↥(G ⊔ T) × ↥(G ⊓ T)) : G × T :=
    (⟨(u z.1 : W) + z.2, G.add_mem (u z.1).property z.2.property.1⟩,
     ⟨(v z.1 : W) - z.2, T.sub_mem (v z.1).property z.2.property.2⟩)
  have hinj : Function.Injective F := by
    rintro ⟨x,w⟩ ⟨y,w'⟩ he
    have h₁ : (u x : W) + w = (u y : W) + w' :=
      congrArg (fun z : G × T => z.1.val) he
    have h₂ : (v x : W) - w = (v y : W) - w' :=
      congrArg (fun z : G × T => z.2.val) he
    have hxy : x = y := by
      apply Subtype.ext
      rw [← huv x, ← huv y]
      calc
        _ = ((u x : W) + w) + ((v x : W) - w) := by abel
        _ = _ := by rw [h₁, h₂]; abel
    subst y
    exact Prod.ext rfl (Subtype.ext (add_left_cancel h₁))
  have hcard := Nat.card_le_card_of_injective F hinj
  rw [Nat.card_prod, Nat.card_prod] at hcard
  unfold Lattice.charge
  rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow
    (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hcard) ht

omit [Finite W] in
theorem intersection_fibre [DecidableEq D] (A : Finset D) (a : D →+ W) (g b : W) (z : D)
    (hz : z ∈ ((slice A a G g) ×ˢ (slice A a T b)).image (fun x => x.1 + x.2)) :
    ∃ c : W,
      (((slice A a G g) ×ˢ (slice A a T b)).filter (fun x => x.1 + x.2 = z)).card ≤
        (slice A a (G ⊓ T) c).card := by
  obtain ⟨⟨x,y⟩,hxy,e⟩ := mem_image.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  refine ⟨a x, card_le_card_of_injOn Prod.fst ?_ ?_⟩
  · rintro ⟨r,s⟩ h
    obtain ⟨hrs,e'⟩ := mem_filter.mp h
    obtain ⟨hr,hs⟩ := mem_product.mp hrs
    have he : r - x = y - s := sub_eq_sub_iff_add_eq_add.mpr (e'.trans (by
      simpa [add_comm] using e.symm))
    refine mem_slice.mpr ⟨(mem_slice.mp hr).1, ?_, ?_⟩
    · simpa using G.sub_mem (mem_slice.mp hr).2 (mem_slice.mp hx).2
    · change a r - a x ∈ T
      rw [← map_sub, he, map_sub]
      simpa using T.sub_mem (mem_slice.mp hy).2 (mem_slice.mp hs).2
  · intro x hx y hy he
    have he' := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    rw [he] at he'
    exact Prod.ext he (add_left_cancel he')

end Cut

end BeyondBox
