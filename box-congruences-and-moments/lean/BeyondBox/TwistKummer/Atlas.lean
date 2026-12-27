module

public import BeyondBox.TwistKummer.Packing
public import BeyondBox.TwistKummer.Projection
public import Mathlib.Data.Fintype.EquivFin

/-!
# Eight explicit bounded charts for the affine Kummer surface
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistKummer.Kummer


/-- The projective chordal distance for the sup norm, divided by two. -/
def chord (x y : ℝ) := |x-y| / (2 * max 1 |x| * max 1 |y|)

def chartValue (x : ℝ) := ((if |x| ≤ 1 then x else x⁻¹) + 1) / 2

theorem chart_unit (x : ℝ) : chartValue x ∈ Set.Icc (0:ℝ) 1 := by
  have h : |if |x| ≤ 1 then x else x⁻¹| ≤ 1 := by
    split_ifs with hx
    · exact hx
    rw [abs_inv]
    exact inv_le_one_of_one_le₀ (le_of_not_ge hx)
  obtain ⟨hl, hu⟩ := abs_le.mp h
  unfold chartValue
  exact ⟨by linarith, by linarith⟩

theorem chord_pos {x y : ℚ} (h : x ≠ y) : 0 < chord x y := by
  have hd : (x:ℝ) - (y:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  exact div_pos (abs_pos.mpr hd) (by positivity)

theorem chord_chart {x y : ℝ} (he : decide (|x| ≤ 1) = decide (|y| ≤ 1)) :
    chord x y = |chartValue x - chartValue y| := by
  have hiff : |x| ≤ 1 ↔ |y| ≤ 1 := by simpa using he
  unfold chord chartValue
  by_cases hx : |x| ≤ 1
  · have hy := hiff.mp hx
    rw [ite_eq_left hx, ite_eq_left hy, max_eq_left hx, max_eq_left hy,
      show (x+1)/2 - (y+1)/2 = (x-y)/2 by ring, abs_div]
    norm_num
  have hy := mt hiff.mpr hx
  have hxn : x ≠ 0 := by rintro rfl; simp at hx
  have hyn : y ≠ 0 := by rintro rfl; simp at hy
  rw [ite_eq_right hx, ite_eq_right hy, max_eq_right (le_of_not_ge hx), max_eq_right (le_of_not_ge hy),
    show (x⁻¹+1)/2 - (y⁻¹+1)/2 = (y-x)/(2*x*y) by field_simp; ring,
    abs_div, abs_mul, abs_mul, abs_sub_comm y x, abs_of_pos (by norm_num : (0:ℝ) < 2)]

variable {f : ℚ → ℚ}

/-- Away from the equal-base locus this is pullback of a product
chordal distance. The other sheet over the same base point must be
treated separately. On that graph the logarithmic cost is zero. -/
def distance (p q : Kummer f) : ℝ :=
  if p.u = q.u ∧ p.v = q.v then (if p.z = q.z then 0 else 1)
  else max (chord p.u q.u) (chord p.v q.v)

theorem distance_pos (p q : Kummer f) (hn : p ≠ q) : 0 < distance p q := by
  unfold distance
  by_cases h : p.u = q.u ∧ p.v = q.v
  · have hz : p.z ≠ q.z := fun hz ↦ hn (Kummer.ext h.1 h.2 hz)
    rw [ite_eq_left h, ite_eq_right hz]
    exact one_pos
  rw [ite_eq_right h]
  by_cases hu : p.u = q.u
  · exact lt_max_of_lt_right (chord_pos (fun hv ↦ h ⟨hu, hv⟩))
  exact lt_max_of_lt_left (chord_pos hu)

def tags (p : Kummer f) : Bool × Bool × Bool :=
  (decide (0 < p.z), decide (|(p.u:ℝ)| ≤ 1), decide (|(p.v:ℝ)| ≤ 1))

def coords (p : Kummer f) (i : Fin 2) : ℝ :=
  if i = 0 then chartValue p.u else chartValue p.v

theorem tags_z {p q : Kummer f} (h : tags p = tags q) (hu : p.u = q.u) (hv : p.v = q.v) :
    p.z = q.z := by
  have hs : p.z^2 = q.z^2 := by rw [p.equation, q.equation, hu, hv]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
  · exact he
  have hh : 0 < p.z ↔ 0 < q.z := by simpa [tags] using congrArg Prod.fst h
  rcases lt_or_gt_of_ne p.nz with hn | hn
  · have hp : 0 < q.z := by linarith
    exact (hn.not_ge (hh.mpr hp).le).elim
  have hp := hh.mp hn
  linarith

theorem controls (p q : Kummer f) (h : tags p = tags q) :
    ∃ i, distance p q ≤ |coords p i - coords q i| := by
  unfold distance
  by_cases he : p.u = q.u ∧ p.v = q.v
  · rw [ite_eq_left he, ite_eq_left (tags_z h he.1 he.2)]
    exact ⟨0, abs_nonneg _⟩
  rw [ite_eq_right he]
  have hu := chord_chart (x := p.u) (y := q.u) (congrArg (fun a ↦ a.2.1) h)
  have hv := chord_chart (x := p.v) (y := q.v) (congrArg (fun a ↦ a.2.2) h)
  rcases le_total (chord p.u q.u) (chord p.v q.v) with hl | hl
  · refine ⟨1, ?_⟩
    rw [max_eq_right hl, hv]
    simp [coords]
  · refine ⟨0, ?_⟩
    rw [max_eq_left hl, hu]
    simp [coords]

def atlas (f : ℚ → ℚ) : Atlas (@distance f) where
  n := Fintype.card (Bool × Bool × Bool)
  chart p := Fintype.equivFin _ (tags p)
  coord := coords
  unit p i := by unfold coords; split <;> exact chart_unit _
  pos := distance_pos
  controls p q h := controls p q ((Fintype.equivFin _).injective h)

end BeyondBox.TwistKummer.Kummer
