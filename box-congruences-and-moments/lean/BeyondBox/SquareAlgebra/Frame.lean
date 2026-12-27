module

public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Group.Units.Basic

/-!
# A logarithmic frame from two syzygies
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BeyondBox.SquareAlgebra

/-- Three coordinates used for a cone vector, or on a chart for a vector
and its logarithmic derivative. -/
structure Vec (K : Type*) where
  x : K
  y : K
  z : K

namespace Vec

variable {K : Type*} [CommRing K]

def dot (a b : Vec K) : K := a.x * b.x + a.y * b.y + a.z * b.z

def cross (a b : Vec K) : Vec K :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

def scale (c : K) (a : Vec K) : Vec K := ⟨c*a.x, c*a.y, c*a.z⟩

def add (a b : Vec K) : Vec K := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩

def combine (a b : Vec K) (t : K × K) : Vec K := (a.scale t.1).add (b.scale t.2)

def coords (a b n x : Vec K) : K × K := (x.dot (b.cross n), x.dot (n.cross a))

omit [CommRing K] in
theorem ext {a b : Vec K} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a
  cases b
  congr

theorem dot_cross_left (a b : Vec K) : a.dot (a.cross b) = 0 := by
  simp only [dot, cross]
  ring

theorem dot_cross_right (a b : Vec K) : b.dot (a.cross b) = 0 := by
  simp only [dot, cross]
  ring

theorem dot_scale (c : K) (a b : Vec K) : a.dot (b.scale c) = c * a.dot b := by
  simp only [scale, dot]
  ring

theorem scale_dot (c : K) (a b : Vec K) : (a.scale c).dot b = c * a.dot b := by
  simp only [scale, dot]
  ring

theorem cramer (a b n x : Vec K) :
    (combine a b (coords a b n x)).add (n.scale (x.dot (a.cross b))) =
      x.scale (n.dot (a.cross b)) := by
  apply ext <;> simp only [combine, coords, scale, add, dot, cross] <;> ring

theorem coords_combine (a b n : Vec K) (h : n.dot (a.cross b) = 1) (t : K × K) :
    coords a b n (combine a b t) = t := by
  have e : coords a b n (combine a b t) =
      (t.1 * n.dot (a.cross b), t.2 * n.dot (a.cross b)) := by
    apply Prod.ext <;> simp only [coords, combine, scale, add, dot, cross] <;> ring
  rw [e, h, mul_one, mul_one]

theorem combine_dot (a b : Vec K) (t : K × K) :
    (combine a b t).dot (a.cross b) = 0 := by
  simp only [combine, scale, add, dot, cross]
  ring

theorem basis_of_det_one (a b n : Vec K) (h : n.dot (a.cross b) = 1) (x : Vec K) :
    x.dot (a.cross b) = 0 ↔ ∃! t : K × K, combine a b t = x := by
  constructor
  · intro hx
    refine ⟨coords a b n x, ?_, ?_⟩
    · have e := cramer a b n x
      rw [hx, h] at e
      simpa only [scale, add, zero_mul, add_zero, one_mul] using e
    · intro t ht
      rw [← ht, coords_combine _ _ _ h]
  · rintro ⟨t, rfl, _⟩
    exact combine_dot _ _ _

/-- If the cross product is a unit multiple of a unimodular row, the
columns freely generate its kernel, even over a ring with zero divisors. -/
theorem basis_of_cross (a b g : Vec K) {c : K} (hc : IsUnit c) (hg : a.cross b = g.scale c)
    (hs : ∃ n : Vec K, n.dot g = 1) (x : Vec K) :
    x.dot g = 0 ↔ ∃! t : K × K, combine a b t = x := by
  obtain ⟨n, hn⟩ := hs
  obtain ⟨u, rfl⟩ := hc
  have h : (n.scale (↑(u⁻¹) : K)).dot (a.cross b) = 1 := by
    rw [scale_dot, hg, dot_scale, hn, mul_one, Units.inv_mul]
  have hi := u.isUnit.mul_right_inj (b := x.dot g) (c := 0)
  rw [mul_zero] at hi
  rw [← basis_of_det_one _ _ _ h, hg, dot_scale, hi]

end Vec

end BeyondBox.SquareAlgebra
