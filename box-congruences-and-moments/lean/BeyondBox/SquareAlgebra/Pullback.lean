module

public import BeyondBox.SquareAlgebra.Charts
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Regular pullback along a monomial boundary
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

variable {R : Type*} [CommRing R] {D : Derivation ℤ R R}

/-- The logarithmic derivative along a divisor is regular. -/
def Tangent (D : Derivation ℤ R R) (f : R) : Prop := ∃ c : R, D f = c*f

theorem Tangent.unit {f : R} (hf : IsUnit f) : Tangent D f := by
  obtain ⟨u,rfl⟩ := hf
  exact ⟨D (u : R) * (↑(u⁻¹) : R), by rw [mul_assoc, Units.inv_mul, mul_one]⟩

theorem Tangent.mul {f g : R} (h : Tangent D f) (h' : Tangent D g) :
    Tangent D (f*g) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  refine ⟨a+b, ?_⟩
  rw [D.leibniz, ha, hb, smul_eq_mul, smul_eq_mul]
  ring

theorem Tangent.pow {f : R} (h : Tangent D f) (n : ℕ) : Tangent D (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Tangent.unit isUnit_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Tangent.monomial {ι : Type*} (S : Finset ι) (f : ι → R) (n : ι → ℕ) {u : R}
    (hu : IsUnit u) (ht : ∀ i ∈ S, Tangent D (f i)) :
    Tangent D (u * ∏ i ∈ S, f i ^ n i) := by
  apply (Tangent.unit hu).mul
  induction S using Finset.induction_on with
  | empty => rw [prod_empty]; exact Tangent.unit isUnit_one
  | @insert i S hi ih =>
    rw [prod_insert hi]
    exact ((ht i (mem_insert_self i S)).pow _).mul
      (ih fun j hj => ht j (mem_insert_of_mem hj))

private theorem deriv_numeral (D : Derivation ℤ R R) (n : ℕ) [n.AtLeastTwo] :
    D (OfNat.ofNat n : R) = 0 := D.map_natCast n

set_option maxHeartbeats 1100000 in
theorem deriv_center (D : Derivation ℤ R R) (d t w : R) :
    D (Rc d t w) = D d * (grad d t w).x + D t * (grad d t w).y + D w * (grad d t w).z := by
  simp [Rc, grad, nsmul_eq_mul, smul_eq_mul]
  rw [deriv_numeral D 96875, deriv_numeral D 422907, deriv_numeral D 6250,
    deriv_numeral D 1319, deriv_numeral D 103132, deriv_numeral D 166,
    deriv_numeral D 8244, deriv_numeral D 4, deriv_numeral D 216]
  ring

theorem pullback_D {t w : R} (hp : IsUnit (243 : R)) (hs : ∃ n : Vec R, n.dot (rowD t w) = 1)
    (h : Tangent D (Rc 1 t w)) :
    ∃ c : R × R, let v := Vec.combine (onD t w (L₁ 1 t w)) (onD t w (L₂ 1 t w)) c; v.x = D t ∧ v.y = D w := by
  obtain ⟨a,ha⟩ := h
  rw [deriv_center, D.map_one_eq_zero, zero_mul, zero_add] at ha
  obtain ⟨c, hc, _⟩ := (log_frame_D t w hp hs ⟨D t, D w, a⟩).mp ha
  exact ⟨c, congrArg Vec.x hc, congrArg Vec.y hc⟩

theorem pullback_T {d w : R} (hp : IsUnit (243 : R)) (hs : ∃ n : Vec R, n.dot (rowT d w) = 1)
    (h : Tangent D (Rc d 1 w)) :
    ∃ c : R × R, let v := Vec.combine (onT d w (L₁ d 1 w)) (onT d w (L₂ d 1 w)) c; v.x = D d ∧ v.y = D w := by
  obtain ⟨a,ha⟩ := h
  rw [deriv_center, D.map_one_eq_zero, zero_mul, add_zero] at ha
  obtain ⟨c, hc, _⟩ := (log_frame_T d w hp hs ⟨D d, D w, a⟩).mp ha
  exact ⟨c, congrArg Vec.x hc, congrArg Vec.y hc⟩

end BeyondBox.SquareAlgebra
