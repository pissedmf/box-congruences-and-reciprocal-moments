module

public import BeyondBox.Series.Recurrence

/-!
# Boundedness for rational parameters of polynomial maps
-/

@[expose] public section

noncomputable section

open Finset PowerSeries BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Series

variable {F : Type*} [Field F] {D : Scale F} {x y B : F⟦X⟧} {a b c q r : ℝ}

theorem Bdd.sub (hx : Bdd D x) (hy : Bdd D y) : Bdd D (x-y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨min a b,D.series.sub (ha.lower (min_le_left _ _)) (hb.lower (min_le_right _ _))⟩

theorem Bdd.mul (hx : Bdd D x) (hy : Bdd D y) : Bdd D (x*y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a+b,ha.mul hb⟩

theorem RealOrders.constant (hD : RealOrders D) (u : F) : Bdd D (C u) := by
  by_cases h : u = 0
  · rw [h,map_zero]; exact ⟨0,D.series.zero _⟩
  obtain ⟨s,hs⟩ := hD u h
  exact ⟨s,D.constant hs.high⟩

theorem polynomial (hD : RealOrders D) (hf : Bdd D B) (hx : Bdd D (B*x))
    (hn : constantCoeff B ≠ 0) {P : Polynomial F}
    (hd : 0 < P.natDegree) (hu : Bdd D (Polynomial.aeval x P)) :
    Bdd D x := by
  let m := P.natDegree
  let p (i : ℕ) := C (P.coeff i)
  let Z := Polynomial.aeval x P
  let z (i : ℕ) := if i=0 then Z else 0
  let A := C (P.coeff m)⁻¹
  have iden : A * p m = 1 := by
    rw [show A * p m = C ((P.coeff m)⁻¹ * P.coeff m) from (map_mul _ _ _).symm,
      inv_mul_cancel₀ (show P.coeff m ≠ 0 from Polynomial.leadingCoeff_ne_zero.mpr
        (Polynomial.ne_zero_of_natDegree_gt hd)),map_one]
  have he : Z = (∑ i ∈ range m, p i * x^i) + p m * x^m := by
    unfold Z
    rw [Polynomial.aeval_eq_sum_range,sum_range_succ]
    simp only [Algebra.smul_def]
    rfl
  have hv : ∑ i ∈ range m, z i * x^i = Z := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hd)]
    · simp [z]
    exact fun i _ hi => by simp [z,hi]
  apply integral (d := m) hD hf hx hn (fun i => A*(z i - p i))
  · intro i _
    have hz : Bdd D (z i) := by
      by_cases hi : i = 0
      · simpa [z,hi,Z] using hu
      simp only [z,ite_eq_right hi]
      exact ⟨0,D.series.zero _⟩
    exact (hD.constant _).mul (hz.sub (hD.constant _))
  simp only [mul_assoc A,sub_mul,← mul_sum,sum_sub_distrib,hv]
  rw [he,add_sub_cancel_left,← mul_assoc,iden,one_mul]

end BeyondBox.Series
