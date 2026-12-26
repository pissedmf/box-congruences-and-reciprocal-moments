module

public import BeyondBox.Cut.Image
public import BoxMoments.Counting.Tiles

/-!
# A genuine partition by aligned half-open boxes

The covering argument chooses a common terminal shape. Realigning this
shape costs at most 3^n by the box library. Every original point has a
unique tile and every truncated edge piece inherits the flat estimates.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {h g : Widths ι}

theorem Widths.grid_sites (h : Widths ι) : h.grid = sites (fun _ => -1) h.side := by
  simp [Widths.grid, sites, interval]

theorem Widths.side_mono (hs : g.grid ⊆ h.grid) (i : ι) : g.side i ≤ h.side i := by
  let x (j : ι) := if j = i then (g.side i : ℤ) - 1 else 0
  have hx : x ∈ g.grid := by
    apply (g.mem_grid _).mpr
    intro j
    have hi := g.pos i
    have hj := g.pos j
    unfold x
    split <;> subst_vars <;> omega
  have hi := (h.mem_grid _).mp (hs hx) i
  simp only [x, ite_true] at hi
  omega

def offset (g : Widths ι) (u : ι → ℕ) (i : ι) : ℤ := (g.side i : ℤ) * (u i : ℤ)

theorem partition (x : ι → ℤ) (hx : x ∈ h.grid) (g : Widths ι) :
    ∃! u : Tiles.index h.side g.side, x - offset g u ∈ g.grid := by
  rw [h.grid_sites] at hx
  obtain ⟨b,hb,hx'⟩ := Tiles.cover g.pos hx
  have hv : x - offset g b ∈ g.grid := by
    apply (g.mem_grid _).mpr
    intro i
    have hh := mem_interval.mp (mem_sites.mp hx' i)
    simp only [Tiles.start, Nat.cast_mul] at hh
    rw [Pi.sub_apply,offset]
    omega
  refine ⟨⟨b,hb⟩,hv,?_⟩
  intro c hc
  apply Subtype.ext
  funext i
  have key (a : ι → ℕ) (ha : x - offset g a ∈ g.grid) :
      x i / (g.side i : ℤ) = a i := by
    have hh := (g.mem_grid _).mp ha i
    rw [Pi.sub_apply,offset] at hh
    have hp : 0 < (g.side i : ℤ) := by exact_mod_cast g.pos i
    apply le_antisymm
    · apply Int.le_of_lt_add_one
      rw [Int.ediv_lt_iff_lt_mul hp, add_mul, one_mul, mul_comm (a i : ℤ)]
      omega
    · rw [Int.le_ediv_iff_mul_le hp, mul_comm]
      omega
  exact Int.ofNat_inj.mp ((key c hc).symm.trans (key _ hv))

theorem tile_count {C : Finset (ι → ℤ)} (hs : g.grid ⊆ h.grid)
    (hc : Covers h.grid g.grid C) :
    ((Tiles.index h.side g.side).card : ℝ) ≤ 3 ^ Fintype.card ι * C.card := by
  have he : Tiles.width (sides g.side) = g.side := by ext; simp [Tiles.width, sides]
  have hi := Tiles.count (H := h.side) (sides_ge_one g.pos)
    (fun i => Nat.cast_le.mpr (Widths.side_mono hs i))
  rw [he] at hi
  apply hi.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [prod_div_distrib]
  have hp := zero_lt_one.trans_le (volume_ge_one g.pos)
  apply (div_le_iff₀ hp).mpr
  have hb : (h.grid.card : ℝ) ≤ C.card * (g.grid.card : ℝ) :=
    hc.bound h.grid Subset.rfl fun _ _ _ hsub _ => Nat.cast_le.mpr (card_le_card hsub)
  rw [h.grid_sites, g.grid_sites, sites_card, sites_card] at hb
  exact hb

variable {W : Type*} [AddCommGroup W] [Finite W]

theorem phi_mono {α : Type*} {A B : Finset α} (hs : A ⊆ B) (f : α → W) (t : ℝ) :
    phi A f t ≤ phi B f t := by
  obtain ⟨T,b,ha⟩ := phi_attained A f t
  rw [ha]
  exact (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs)))
    (Lattice.charge_pos T t).le).trans (slice_le B f t T b)

theorem translated_piece (a : (ι → ℤ) →+ W) (t : ℝ) (b : W) (g : Widths ι)
    (u : ι → ℕ) (E : Finset (ι → ℤ)) (he : ∀ x ∈ E, x - offset g u ∈ g.grid) :
    phi E (fun x => a x + b) t ≤ phi g.grid a t := by
  rw [phi_translate]
  obtain ⟨T,c,hc⟩ := phi_attained E a t
  rw [hc]
  apply le_trans _ (slice_le g.grid a t T (c - a (offset g u)))
  apply div_le_div_of_nonneg_right _ (Lattice.charge_pos T t).le
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun x => x - offset g u) ?_
    (fun _ _ _ _ h => sub_left_inj.mp h)
  intro x hx
  refine mem_slice.mpr ⟨he x (mem_slice.mp hx).1, ?_⟩
  rw [map_sub, sub_sub_sub_cancel_right]
  exact (mem_slice.mp hx).2

end BeyondBox
