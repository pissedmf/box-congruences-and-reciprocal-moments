module

public import BeyondBox.Cut.Transfer

/-!
# A flat intersection inequality on a finite grid

Taking sums of two families on the original box only doubles each width.
This costs 2^n in the estimate. With this loss, maximizing counts on affine
cosets obey the multiplicative inequality needed for a common direction.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.Cut

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Finite W]
  (h : Widths ι) (a : (ι → ℤ) →+ W) (t : ℝ) (G T : AddSubgroup W)

def density : ℝ :=
  let := Fintype.ofFinite W
  univ.sup' univ_nonempty (fun b : W => ((slice h.grid a G b).card : ℝ) / Lattice.charge G t)

theorem density_at : ∃ b : W,
    ((slice h.grid a G b).card : ℝ) = density h a t G * Lattice.charge G t := by
  let := Fintype.ofFinite W
  obtain ⟨b, _, he⟩ := exists_mem_eq_sup' univ_nonempty
    (fun b : W => ((slice h.grid a G b).card : ℝ) / Lattice.charge G t)
  exact ⟨b, (div_eq_iff (Lattice.charge_pos G t).ne').mp he.symm⟩

theorem le_density (b : W) :
    ((slice h.grid a G b).card : ℝ) ≤ density h a t G * Lattice.charge G t := by
  let := Fintype.ofFinite W
  apply (div_le_iff₀ (Lattice.charge_pos G t)).mp
  exact le_sup' (fun b : W => ((slice h.grid a G b).card : ℝ) / Lattice.charge G t)
    (mem_univ b)

theorem density_nonneg : 0 ≤ density h a t G := by
  have := (Nat.cast_nonneg _).trans (le_density h a t G 0)
  exact nonneg_of_mul_nonneg_left this (Lattice.charge_pos _ _)

theorem density_le : density h a t G ≤ phi h.grid a t := by
  obtain ⟨b, he⟩ := density_at h a t G
  rw [← (div_eq_iff (Lattice.charge_pos G t).ne').mpr he]
  exact slice_le _ _ _ _ _

theorem max_density : ∃ G, density h a t G = phi h.grid a t := by
  obtain ⟨G,b,he⟩ := phi_attained h.grid a t
  refine ⟨G, le_antisymm (density_le h a t G) ?_⟩
  rw [he]
  exact (div_le_iff₀ (Lattice.charge_pos G t)).mpr (le_density h a t G b)

theorem density_mono {g : Widths ι} (hs : g.grid ⊆ h.grid) :
    density g a t G ≤ density h a t G := by
  obtain ⟨b, he⟩ := density_at g a t G
  apply le_of_mul_le_mul_right _ (Lattice.charge_pos G t)
  rw [← he]
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))).trans
    (le_density h a t G b)

theorem sum_bound (g b : W) :
    ((slice h.grid a G g).card : ℝ) * (slice h.grid a T b).card ≤
      (overhead (Fintype.card ι) * (phi h.grid a t * Lattice.charge (G ⊔ T) t)) *
      (density h a t (G ⊓ T) * Lattice.charge (G ⊓ T) t) := by
  let A := slice h.grid a G g ×ˢ slice h.grid a T b
  let F (x : (ι → ℤ) × (ι → ℤ)) := x.1 + x.2
  have him : A.image F ⊆ slice h.double.grid a (G ⊔ T) (g+b) := by
    intro z hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    refine mem_slice.mpr ⟨h.sum_in_double (mem_slice.mp hx).1 (mem_slice.mp hy).1, ?_⟩
    change a (x+y) - (g+b) ∈ _
    rw [map_add, add_sub_add_comm]
    exact AddSubgroup.mem_sup.mpr ⟨_,(mem_slice.mp hx).2, _,(mem_slice.mp hy).2,rfl⟩
  rw [← Nat.cast_mul, ← card_product]
  refine (count_by_images A F ?_).trans (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card him)).trans (double_bound h a (G ⊔ T) _ t))
    (mul_nonneg (density_nonneg h a t (G ⊓ T)) (Lattice.charge_pos _ _).le))
  intro z hz
  obtain ⟨c,hc⟩ := intersection_fibre G T h.grid a g b z hz
  exact (Nat.cast_le.mpr hc).trans (le_density h a t _ c)

/-- Approximate supermodularity, proved at the level of finite coset counts. -/
theorem intersection (ht : 0 ≤ t) :
    density h a t G * density h a t T ≤
      overhead (Fintype.card ι) * phi h.grid a t * density h a t (G ⊓ T) := by
  obtain ⟨g,hg⟩ := density_at h a t G
  obtain ⟨b,hb⟩ := density_at h a t T
  have hsum := sum_bound h a t G T g b
  rw [hg,hb,mul_mul_mul_comm, ← mul_assoc (overhead _) (phi _ _ _),
    mul_mul_mul_comm (overhead _ * _)] at hsum
  apply le_of_mul_le_mul_right _ (mul_pos (Lattice.charge_pos G t) (Lattice.charge_pos T t))
  exact hsum.trans (mul_le_mul_of_nonneg_left (charge_product G T ht)
    (mul_nonneg (mul_nonneg (zero_le_one.trans (one_le_overhead _))
      (phi_nonneg _ _ _)) (density_nonneg _ _ _ _)))

end BeyondBox.Cut
