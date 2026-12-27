module

public import BeyondBox.SquareAlgebra.Recover

/-!
# The dual frame is regular on logarithmic tangent vectors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Icosahedron

variable {K A : Type*} [Field K] [CommRing A]

/-- Data of a point on one of the two affine charts, tested by one logarithmic
derivation of a local algebra. The weight multiplier converts the generic form
on D to the chosen chart. -/
inductive ChartImage (ι : A →+* K) (D : Derivation ℤ A A) (u v : K) : K → Prop
  | chartD (t w : A) (ht : ι t = 2*u+15) (hw : ι w = v+90)
      (hs : ∃ n : Vec A, n.dot (rowD t w) = 1)
      (h : Tangent D (Rc 1 t w)) : ChartImage ι D u v 1
  | chartT (z r : A) (hz : ι z * (2*u+15) = 1) (hr : ι r = (ι z)^3*(v+90))
      (hs : ∃ n : Vec A, n.dot (rowT z r) = 1)
      (h : Tangent D (Rc z 1 r)) : ChartImage ι D u v ((2*u+15)^2)

variable [CharZero K]

/- Both dual coordinate functions lie in the local algebra after changing
the trivialization by its specified degree-two multiplier. -/
set_option maxHeartbeats 700000 in
theorem integral_forms (ι : A →+* K) (D : Derivation ℤ A A) (E : Derivation ℤ K K)
    (hp : IsUnit (243 : A)) (he : ∀ x, ι (D x) = E (ι x)) {u v m : K} (hf : F u v ≠ 0)
    (hi : ChartImage ι D u v m) :
    ∃ s t : A, ι s = m * dual₁ u v E ∧ ι t = m * dual₂ u v E := by
  cases hi with
  | chartD t w ht hw hs h =>
    obtain ⟨r, hx, hy⟩ := pullback_D hp hs h
    refine ⟨r.1, r.2, ?_⟩
    rw [one_mul, one_mul]
    apply recover_duals E hf (ι r.1, ι r.2)
    · simpa only [Vec.combine, Vec.add, Vec.scale, firstCol, secondCol, onD, L₁, L₂, map_ofNat,
        map_one, map_mul, map_sub, map_add, map_neg, map_pow, he, ht, hw] using congrArg ι hx
    · simpa only [Vec.combine, Vec.add, Vec.scale, firstCol, secondCol, onD, L₁, L₂, map_ofNat,
        map_one, map_mul, map_sub, map_add, map_neg, map_pow, he, ht, hw] using congrArg ι hy
  | chartT z r hz hr hs h =>
    obtain ⟨a, hx, hy⟩ := pullback_T hp hs h
    have hm := recover_over_T E (w := v+90) hz (ι a.1, ι a.2)
    have hh : (Vec.combine (firstCol u v) (secondCol u v) ((ι z)^2*ι a.1, (ι z)^2*ι a.2)).x = E (2*u+15) ∧
        (Vec.combine (firstCol u v) (secondCol u v) ((ι z)^2*ι a.1, (ι z)^2*ι a.2)).y = E (v+90) := by
      apply hm
      · simpa only [Vec.combine, Vec.add, Vec.scale, onT, L₁, L₂, map_ofNat,
          map_one, map_mul, map_sub, map_add, map_neg, map_pow, he, hr] using congrArg ι hx
      · simpa only [Vec.combine, Vec.add, Vec.scale, onT, L₁, L₂, map_ofNat,
          map_one, map_mul, map_sub, map_add, map_neg, map_pow, he, hr] using congrArg ι hy
    obtain ⟨h₁, h₂⟩ := recover_duals E hf ((ι z)^2*ι a.1, (ι z)^2*ι a.2) hh.1 hh.2
    have hz' : (2*u+15)^2 * (ι z)^2 = 1 := by rw [mul_comm, ← mul_pow, hz, one_pow]
    refine ⟨a.1, a.2, ?_⟩
    dsimp only at h₁ h₂
    rw [← h₁, ← h₂, ← mul_assoc, hz', one_mul, ← mul_assoc, hz', one_mul]
    exact ⟨rfl, rfl⟩

end BeyondBox.SquareAlgebra
