module

public import BeyondBox.Endpoint.Square

/-!
# Using the diagonal by doubling the larger coordinate
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Limit
open scoped Topology

namespace Endpoint

variable {α C H K s t ε X : ℝ} {m n p q M N u v d k : ℕ} {r : ℚ}

def half (q M : ℕ) := (collection q M).filter fun v => v.1 ≤ v.2

theorem folded (q M : ℕ) : (collection q M).card ≤ 2*(half q M).card := by
  have hi : collection q M ⊆ half q M ∪ (half q M).image Prod.swap := by
    rintro ⟨u,v⟩ hp
    rcases le_total u v with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    refine mem_union_right _ (mem_image.mpr ⟨(v,u),mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hv,hu⟩,?_⟩,h⟩,rfl⟩)
    exact (mul_comm u v) ▸ (show q ∣ u*v from he)
  rw [two_mul]
  exact (card_le_card hi).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem half_mem {u v : ℕ} :
    (u,v) ∈ half q M ↔ 0 < u ∧ u ≤ v ∧ v ≤ M ∧ q ∣ u*v := by
  simp only [half,collection,segmentN,mem_filter,mem_product,mem_Icc]
  grind

theorem fold (hu : 0 < u) (hv : u ≤ v) :
    (2*v+u)^2-(2*v-u)^2=8*(u*v) := by
  rw [Limit.diff (by omega),show 2*v+u-(2*v-u) = 2*u by omega,
    show 2*v+u+(2*v-u)=4*v by omega]
  ring

theorem many (P : ℕ → Prop) (hh : ∀ w : ℕ, w ≤ (3*M)^2 → q ∣ w → P w) :
    (half q M).card ≤ (pairs P (3*M)).card := by
  refine card_le_card_of_injOn (fun a => (2*a.2-a.1,2*a.2+a.1)) ?_ ?_
  · rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv,hm,hd⟩ := half_mem.mp hp
    refine mem_pairs.mpr ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,hh _ ?_ ?_⟩
    · exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (by dsimp; omega) 2)
    rw [fold hu hv]
    exact hd.mul_left _
  rintro ⟨u,v⟩ hp ⟨u',v'⟩ hp' he
  obtain ⟨hu,hv,hm,hd⟩ := half_mem.mp hp
  obtain ⟨hu',hv',hm',hd'⟩ := half_mem.mp hp'
  simp only [Prod.mk.injEq] at he ⊢
  omega

end Endpoint

end BeyondBox.Pairs
