module

public import BeyondBox.TwistAsymptotic.Resonance
public import BeyondBox.TwistRootBounds.Lift
public import BeyondBox.TwistRootBounds.Affine

/-!
# Monicity and the affine root modulo the full square
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossPrime

open TwistAsymptotic TwistRootBounds

variable {A B : ℤ} {a b m : ℕ}

theorem indivisible (h : a.Coprime b) (hd : (m:ℤ) ∣ binary A B a b) :
    IsCoprime (m:ℤ) (b:ℤ) := by
  have hc : IsCoprime (a:ℤ) (b:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using h)
  apply IsCoprime.of_isCoprime_of_dvd_left _ hd
  rw [show binary A B a b = (a:ℤ)^3 + b*(A*a*b + B*(b:ℤ)^2) by unfold binary; ring]
  exact ((show IsCoprime (b:ℤ) ((a:ℤ)^3) from hc.symm.pow_right).add_mul_left_right _).symm

theorem root_of_pair (hm : 0 < m) (h : a.Coprime b) (hd : (m:ℤ) ∣ binary A B a b) :
    ∃ y ∈ roots A B m, (m:ℤ) ∣ (a:ℤ) - (y:ℤ)*b := by
  have hc := indivisible h hd
  have hu : IsCoprime (m:ℤ) ((b:ℤ)^3) := hc.pow_right
  obtain ⟨x,z,he⟩ := hc
  let c := (a:ℤ) * z
  have hv : (m:ℤ) ∣ (a:ℤ) - c*b := by
    refine ⟨(a:ℤ)*x,?_⟩
    unfold c
    linear_combination -(a:ℤ) * he
  have hr : (m:ℤ) ∣ f A B c := by
    apply hu.dvd_of_dvd_mul_right
    have hx : f A B c * (b:ℤ)^3 = binary A B a b - ((a:ℤ) - c*b) *
        ((a:ℤ)^2 + c*a*b + (c^2 + A)*(b:ℤ)^2) := by
      unfold f binary
      ring
    rw [hx]
    exact dvd_sub hd (dvd_mul_of_dvd_left hv _)
  obtain ⟨y,hy,hc'⟩ := representative hm hr
  refine ⟨y,hy,?_⟩
  rw [show (a:ℤ) - (y:ℤ)*b = (a - c*b) - (y-c)*b by ring]
  exact dvd_sub hv (dvd_mul_of_dvd_left hc' _)

end BeyondBox.CrossPrime
