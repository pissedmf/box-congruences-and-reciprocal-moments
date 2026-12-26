module

public import BeyondBox.Sparse.Progressions

/-!
# Periods of digit boxes

After cutting, shorten every remaining long side to the characteristic.
The offsets in the resulting mesh all have the *same* output. Thus the
number of these extra tiles is already bounded by the terminal flat count.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.Widths

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {p : ℕ} [Fact p.Prime] (h : Widths ι) (a : (ι → ℤ) →+ (κ → ZMod p))

def truncate (h : Widths ι) (p : ℕ) [NeZero p] : Widths ι :=
  ⟨fun i => min (h.side i) p, fun i => lt_min (h.pos i) (NeZero.pos p)⟩

theorem truncate_sub : (h.truncate p).grid ⊆ h.grid := by
  intro x hx
  refine (h.mem_grid _).mpr fun i => ?_
  have hi := ((h.truncate p).mem_grid _).mp hx i
  exact ⟨hi.1, hi.2.trans_le (Int.ofNat_le.mpr (min_le_left _ _))⟩

omit [Fintype κ] in
theorem mesh_offset {u : ι → ℕ} (hu : u ∈ Tiles.index h.side (h.truncate p).side) :
    offset (h.truncate p) u ∈ h.grid ∧ a (offset (h.truncate p) u) = 0 := by
  have H (i : ι) : (h.truncate p).side i * u i < h.side i := by
    by_contra! he
    exact (mem_range.mp (mem_box.mp hu i)).not_ge
      ((ceilDiv_le_iff_le_mul ((h.truncate p).pos i)).mpr he)
  constructor
  · refine (h.mem_grid _).mpr fun i => ⟨by unfold offset; positivity, ?_⟩
    unfold offset
    exact_mod_cast H i
  · refine (Cut.period a _ 0 ?_).trans (map_zero a)
    intro i
    by_cases hp : p ≤ h.side i
    · simp [offset,truncate,min_eq_right hp]
    · have hu0 : u i = 0 := by
        have hh := H i
        rw [show (h.truncate p).side i = h.side i from min_eq_left (le_of_not_ge hp)] at hh
        by_contra! hn
        exact hh.not_ge (le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero hn))
      simp [offset,hu0]

theorem period_cover (t : ℝ) :
    ∃ C, Covers h.grid (h.truncate p).grid C ∧ (C.card : ℝ) ≤ phi h.grid a t := by
  let C := (Tiles.index h.side (h.truncate p).side).image (offset (h.truncate p))
  refine ⟨C, fun x hx => ?_, ?_⟩
  · obtain ⟨u,hx',_⟩ := partition x hx (h.truncate p)
    exact ⟨_,mem_image_of_mem _ u.property, hx'⟩
  · have hs : C ⊆ slice h.grid a ⊥ 0 := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      have he := h.mesh_offset a hu
      exact mem_slice.mpr ⟨he.1, by simp [he.2]⟩
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    simpa [Lattice.charge] using slice_le h.grid a t ⊥ 0

def loss (n r : ℕ) (P : ℝ) := Cut.threshold n n * Cut.cost r P

theorem bounded_cover {t : ℝ} (ht : 0 ≤ t) {r : ℕ}
    (hr : 2 * Cut.overhead (Fintype.card ι) *
      Cut.ratio (Cut.depth (Fintype.card ι) (Fintype.card ι))^r ≤ 1) :
    let n := Fintype.card ι
    ∃ (g : Widths ι) (C : Finset (ι → ℤ)), g.grid ⊆ h.grid ∧ Covers h.grid g.grid C ∧
      (C.card : ℝ) ≤ loss n r (phi h.grid a t) ∧ (∀ i, g.side i ≤ p) ∧
      ∀ U, IsZLattice ℝ (g.lattice U) → g.score U a t ≤ Cut.geometric n * Cut.threshold n n := by
  obtain ⟨u,D,hs,hD,hc,hg⟩ := Cut.prime_cover a ht hr h 0
  rw [phi_translate] at hc hg
  obtain ⟨E,hE,he⟩ := u.period_cover a t
  obtain ⟨C,hC,hcard⟩ := hD.chain hE
  refine ⟨u.truncate p,C,(u.truncate_sub).trans hs,hC,?_,fun _ => min_le_right _ _,?_⟩
  · refine (Nat.cast_le.mpr hcard).trans ?_
    rw [Nat.cast_mul, mul_comm]
    exact mul_le_mul (he.trans hg) hc (by positivity)
      (zero_le_one.trans (Cut.threshold_one _ _))
  · intro U hU
    have hd := (u.truncate p).determinant_le U a 0 t
    rw [phi_translate] at hd
    exact hd.trans (mul_le_mul
      (Cut.geometric_bounds (U.finrank_le.trans_eq finrank_euclideanSpace)).1
      ((phi_mono u.truncate_sub a t).trans hg)
      (phi_nonneg _ _ _) (zero_le_one.trans (Cut.one_le_geometric _)))

end BeyondBox.Widths
