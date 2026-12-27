module

public import BeyondBox.SquareSieve.Survivors
public import BeyondBox.SquareSieve.Geometry
public import Mathlib.Data.Int.Interval

/-!
# The sample set from the actual open box and prescribed squares
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Icosahedron

def radius : ℝ := geometry_box.choose

theorem radius_pos : 0 < radius := geometry_box.choose_spec.1

theorem inside_geometry {H : ℝ} {x : Triple} (hH : 0 < H) (hx : Inside radius H x) :
    Geometry H x :=
  geometry_box.choose_spec.2 H hH x hx

def slab (B : ℝ) := Finset.Icc (-⌊B⌋) ⌊B⌋

private theorem slab_iff {x : ℤ} {B : ℝ} : x ∈ slab B ↔ (x.natAbs : ℝ) ≤ B := by
  rw [slab,mem_Icc,← abs_le,Nat.cast_natAbs,Int.le_floor]

/-- The initial count takes all integer triples in the open box with the
prescribed square and unit conditions. The weight can vanish inside. -/
def samples : Samples := fun H q =>
  ((slab (2 * H)) ×ˢ (slab H) ×ˢ (slab (3 * H ^ 3))).filter fun x =>
    Inside radius H x ∧ (q : ℤ) ^ 2 ∣ R x.1 x.2.1 x.2.2 ∧
      ∀ p : ℕ, p.Prime → p ∣ q → ¬ (p : ℤ) ∣ x.1 * J x.1 x.2.1

theorem samples_iff {x : Triple} {q : ℕ} {H : ℝ} (hH : 0 < H) :
    x ∈ samples H q ↔ Inside radius H x ∧ (q : ℤ) ^ 2 ∣ R x.1 x.2.1 x.2.2 ∧
      ∀ p : ℕ, p.Prime → p ∣ q → ¬ (p : ℤ) ∣ x.1 * J x.1 x.2.1 := by
  simp only [samples, mem_filter, mem_product, slab_iff]
  exact ⟨And.right, fun h => by
    have hg := inside_geometry hH h.1
    exact ⟨⟨hg.d_size,hg.u_size,hg.v_size⟩,h⟩⟩

abbrev Window := ℝ → ℝ → ℝ → ℝ

/-- A fixed window on the rescaled box, with values clipped to [0,1]. -/
def weight (W : Window) : Weight := fun H x =>
  min 1 (max 0 (W ((x.1 : ℝ) / H) ((x.2.1 : ℝ) / H) ((x.2.2 : ℝ) / H ^ 3)))

theorem samples_weighted (W : Window) (κ : ℝ) : Weighted samples (weight W) κ := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
  intro q _ x hx
  obtain ⟨hi,hq,hu⟩ := (samples_iff hH).mp hx
  exact ⟨⟨inside_geometry hH hi,hq,hu⟩,le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

end BeyondBox.SquareSieve
