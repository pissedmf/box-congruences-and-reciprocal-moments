module

public import BeyondBox.Series.Reduction

/-!
# The coefficient of least order survives after normalizing both sides
-/

@[expose] public section

noncomputable section

open Finset PowerSeries BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Series

variable {F : Type*} [Field F] {D : Scale F} {x y B : F⟦X⟧} {a b c q r : ℝ}

variable {P : Polynomial F}

theorem minimum (hD : RealOrders D) (hp : P ≠ 0) :
    ∃ i v, D.Exact (P.coeff i) v ∧ ∀ j, D.high (P.coeff j) v := by
  have ht (i : ℕ) : ∃ r, P.coeff i ≠ 0 → D.Exact (P.coeff i) r := by
    by_cases hi : P.coeff i = 0
    · exact ⟨0,fun hn => (hn hi).elim⟩
    obtain ⟨r,hr⟩ := hD _ hi
    exact ⟨r,fun _ => hr⟩
  choose v hv using ht
  obtain ⟨i,hi,he⟩ := P.support.exists_min_image v (Polynomial.support_nonempty.mpr hp)
  refine ⟨i,v i,hv i (Polynomial.mem_support_iff.mp hi),fun j => ?_⟩
  by_cases hj : P.coeff j = 0
  · rw [hj]
    exact D.zero _
  exact D.lower (hv j hj).high (he j (Polynomial.mem_support_iff.mpr hj))

theorem order_of_substitution (hD : RealOrders D) (hx : High D x 0) (hz : constantCoeff x = 0)
    (hh : ∃ i, D.Exact (coeff i x) 0)
    (h : High D (Polynomial.aeval x P) q) (n : ℕ) : D.high (P.coeff n) q := by
  by_cases hp : P = 0
  · rw [hp,Polynomial.coeff_zero]
    exact D.zero _
  obtain ⟨i,v,he,hv⟩ := minimum hD hp
  let a := (P.coeff i)⁻¹
  let Q := Polynomial.C a * P
  have hu (j : ℕ) : D.high (Q.coeff j) 0 := by
    unfold Q
    rw [Polynomial.coeff_C_mul]
    exact D.lower (D.mul he.inv.high (hv j)) (by linarith)
  have ha : D.Exact (Q.coeff i) 0 := by
    unfold Q a
    rw [Polynomial.coeff_C_mul,inv_mul_cancel₀ he.nz]
    exact exact_one D
  obtain ⟨j,hj⟩ := survives hx hz hh Q hu ⟨i,ha⟩
  have hv' : High D (Polynomial.aeval x Q) (-v+q) := by
    unfold Q
    rw [map_mul,Polynomial.aeval_C]
    exact D.series.mul (D.constant he.inv.high) h
  have ht := hj.bound (hv' j)
  exact D.lower (hv n) (by linarith)

theorem rescaled (t : F) (P : Polynomial F) (x : F⟦X⟧) :
    rescale t (Polynomial.aeval x P) = Polynomial.aeval (rescale t x) P := by
  have hc : (algebraMap F F⟦X⟧).comp (RingHom.id F) =
      (rescale t).comp (algebraMap F F⟦X⟧) := by
    apply RingHom.ext
    intro a
    change C a = rescale t (C a)
    ext i
    rw [coeff_rescale,coeff_C]
    split
    · subst i
      simp
    simp
  rw [Polynomial.map_aeval_eq_aeval_map hc,Polynomial.map_id]

/-- The coefficient transfer in Projected Curves (12), at a single
valuation. This route works in arbitrary characteristic. -/
theorem transfer [IsAlgClosed F] (hD : RealOrders D) (hx : Bdd D x) (hz : constantCoeff x = 0)
    (ho : coeff 1 x = 1) (h : High D (Polynomial.aeval x P) q) (n : ℕ) :
    D.high (P.coeff n) q := by
  obtain ⟨t,ht,hs,he⟩ := radius hD hx hz ho
  refine order_of_substitution hD hs ?_ he ?_ n
  · rw [← coeff_zero_eq_constantCoeff,coeff_rescale,coeff_zero_eq_constantCoeff,hz,mul_zero]
  rw [← rescaled]
  intro i
  rw [coeff_rescale]
  exact D.lower (D.mul (D.pow i ht) (h i)) (by simp)

end BeyondBox.Series
