module

public import BeyondBox.TwistRank.Curves
public import BeyondBox.TwistRank.Pullback
public import BeyondBox.GranvilleTwists.Kernel
public import Mathlib.RingTheory.EuclideanDomain
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# The rational lift to the double cover of the product
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.TwistRank

open BeyondBox.GranvilleTwists

theorem lift_root {x y : ℤ} (h : kernel x = kernel y) :
    ∃ z : ℤ, z^2 = x*y := by
  refine ⟨kernel y * squarePart x * squarePart y, ?_⟩
  calc
    _ = (kernel x * (squarePart x : ℤ)^2) * (kernel y * (squarePart y : ℤ)^2) := by
      rw [h]; ring
    _ = x*y := by rw [← decomp, ← decomp]

theorem same_kernel {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    kernel x = kernel y ↔ ∃ z : ℚ, z^2 = (x : ℚ)*y := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := lift_root h
    exact ⟨z, by exact_mod_cast hz⟩
  rintro ⟨z,hz⟩
  have ha : (x : ℚ) ≠ 0 := by exact_mod_cast hx
  have hz' : z ≠ 0 := by
    intro he
    have hh := mul_ne_zero ha (show (y : ℚ) ≠ 0 by exact_mod_cast hy)
    rw [← hz, he] at hh
    simp at hh
  refine kernel_scale hx (div_ne_zero hz' ha) ?_
  rw [div_pow,hz]
  field_simp

/-- Cancelling a common denominator in the function-field identity
z^2 = F G gives a reduced square used by the graph test. -/
theorem reduced_product (F G u v : ℚ[X]) (hF : F ≠ 0) (hv : v ≠ 0)
    (h : u^2 = F*G*v^2) :
    ∃ a b : ℚ[X], IsCoprime a b ∧ F*a^2 = G*b^2 := by
  let g := GCDMonoid.gcd u (F*v)
  let a := u / g
  let b := (F*v) / g
  have hfv := mul_ne_zero hF hv
  have hg : g ≠ 0 := gcd_ne_zero_of_right hfv
  have h₁ : g*a=u := EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_left u (F*v))
  have h₂ : g*b=F*v := EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_right u (F*v))
  refine ⟨a,b,isCoprime_div_gcd_div_gcd hfv,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hg)
  calc
    _ = F*(g*a)^2 := by ring
    _ = G*(g*b)^2 := by rw [h₁,h₂,h]; ring
    _ = _ := by ring

theorem LinearGraph.of_product {good : Prop} (F G u v : ℚ[X])
    (hF : Squarefree F) (hG : Squarefree G) (hv : v ≠ 0) (h : u^2 = F*G*v^2)
    (recognize : ∀ a : ℚ, a ≠ 0 → G = C (a^2)*F → good) : LinearGraph good := by
  obtain ⟨a,b,hc,he⟩ := reduced_product F G u v hF.ne_zero hv h
  exact ⟨F,G,a,b,hF,hG,hc,he,recognize⟩

end BeyondBox.TwistRank
