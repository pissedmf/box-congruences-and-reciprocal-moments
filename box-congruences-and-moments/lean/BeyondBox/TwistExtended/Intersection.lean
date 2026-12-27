module

public import BeyondBox.TwistFrames.Main

/-!
# Intersections of distinct lattices at a good prime power
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistExtended

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open BeyondBox.TwistCensus.Branch BeyondBox.TwistEuler

open TwistRootBounds

variable {A B : ℤ} (hd : 4*A^3+27*B^2 ≠ 0)
  {p k t : ℕ} {v : Vec} {r s : Root}

private theorem affine (hs : Span t (1,k) v) :
    (t:ℤ)^2 ∣ v.1 - (k:ℤ)*v.2 := by simpa using hs.2

private theorem both (hs : Span t (1,k) v) (hb : (t:ℤ)^2 ∣ v.2) :
    (t:ℤ)^2 ∣ v.1 ∧ (t:ℤ)^2 ∣ v.2 := by
  refine ⟨?_,hb⟩
  simpa using dvd_add (affine hs) (dvd_mul_of_dvd_right hb (k:ℤ))

include hd in
theorem intersection (hp : p.Prime) (hu : p ∉ bad A B) (hk : 0 < k)
    (hr : IsRoot A B (p^k) r) (hs : IsRoot A B (p^k) s) (hne : r ≠ s)
    (hv : Span (p^k) r v) (hw : Span (p^k) s v) :
    ((p^k:ℕ):ℤ)^2 ∣ v.1 ∧ ((p^k:ℕ):ℤ)^2 ∣ v.2 := by
  rw [← root_mem,prime_power_set A B hp hk,mem_insert,mem_image] at hr hs
  rcases hr with rfl | ⟨x,hx,rfl⟩ <;> rcases hs with rfl | ⟨y,hy,rfl⟩
  · exact (hne rfl).elim
  · exact both hw hv.1
  · exact both hv hw.1
  · have hc : IsCoprime (p:ℤ) ((y:ℤ) - x) := by
      apply coprime_of_prime hp
      intro h
      have he : x ≡ y [MOD p] := Nat.modEq_iff_dvd.mpr h
      rw [← pow_mul] at hx hy
      have hi := good_bij hp (show 0 < k*2 by omega) (good hd hp hu)
      exact hne (congrArg (fun t : ℕ => (1,t)) (hi.injOn hx hy he))
    apply both hv
    rw [Nat.cast_pow]
    apply hc.pow_left.pow_left.dvd_of_dvd_mul_left
    rw [show ((y:ℤ)-x)*v.2 = (v.1 - (x:ℤ)*v.2)-(v.1 - (y:ℤ)*v.2) by ring]
    simpa only [Nat.cast_pow] using dvd_sub (affine hv) (affine hw)

end BeyondBox.TwistExtended
