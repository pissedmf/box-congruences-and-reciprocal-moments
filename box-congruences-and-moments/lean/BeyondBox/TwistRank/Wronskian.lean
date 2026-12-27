module

public import BeyondBox.TwistRank.Models

/-!
# Growth at infinity for a cubic evaluated on coprime coordinates
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.TwistRank

/-- Only simple *rational* roots are needed in the calculation at infinity. -/
def Cubic.simpleRoots (f : Cubic) : Prop :=
  ∀ x : ℚ, f.form x 1 = 0 → 3*x^2+2*f.a*x+f.b ≠ 0

def W (A B : ℚ[X]) : ℚ[X] := derivative A * B - A * derivative B

theorem W_shift (A B : ℚ[X]) (u : ℚ) :
    W (A - C u * B) B = W A B := by
  simp only [W,map_sub,derivative_mul,derivative_C]
  ring

theorem W_bound (A B : ℚ[X]) (h : W A B ≠ 0) :
    (W A B).natDegree < A.natDegree + B.natDegree := by
  have hp : 0 < A.natDegree + B.natDegree := by
    by_contra! he
    have h₁ : derivative A = 0 := derivative_eq_zero.mpr (by omega)
    have h₂ : derivative B = 0 := derivative_eq_zero.mpr (by omega)
    simp [W,h₁,h₂] at h
  unfold W
  refine lt_of_le_of_lt (natDegree_sub_le ..) (max_lt ?_ ?_)
  · by_cases ha : A.natDegree = 0
    · rwa [derivative_eq_zero.mpr ha, zero_mul, natDegree_zero]
    exact lt_of_le_of_lt natDegree_mul_le (by have := natDegree_derivative_lt ha; omega)
  · by_cases hb : B.natDegree = 0
    · rwa [derivative_eq_zero.mpr hb, mul_zero, natDegree_zero]
    exact lt_of_le_of_lt natDegree_mul_le (by have := natDegree_derivative_lt hb; omega)

theorem Cubic.shift (f : Cubic) (A B : ℚ[X]) (u : ℚ) :
    f.form (A+C u*B) B =
      (A^3+C (3*u+f.a)*A^2*B)+C (3*u^2+2*f.a*u+f.b)*(A*B^2)+C (f.form u 1)*B^3 := by
  simp only [form,map_add,map_one,map_pow,map_mul,map_intCast,map_ofNat]
  ring

theorem Cubic.leading (f : Cubic) {A B : ℚ[X]} (h : B.natDegree < A.natDegree) :
    (f.form A B).natDegree = 3*A.natDegree := by
  have h₁ : ((f.a : ℚ[X]) * A^2*B).natDegree < 3*A.natDegree :=
    lt_of_le_of_lt natDegree_mul_le (by
      have hl : ((f.a : ℚ[X])*A^2).natDegree ≤ 0 + 2*A.natDegree := by
        exact natDegree_mul_le.trans (by rw [natDegree_intCast,natDegree_pow])
      omega)
  have h₂ : ((f.b : ℚ[X]) * A * B^2).natDegree < 3*A.natDegree :=
    lt_of_le_of_lt natDegree_mul_le (by
      have hl : ((f.b : ℚ[X])*A).natDegree ≤ 0 + A.natDegree := by
        simpa only [natDegree_intCast] using
          (natDegree_mul_le (p := (f.b : ℚ[X])) (q := A))
      rw [natDegree_pow]
      omega)
  have h₃ : ((f.c : ℚ[X]) * B^3).natDegree < 3*A.natDegree :=
    lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_intCast,natDegree_pow]; omega)
  have e : (A^3).natDegree = 3*A.natDegree := natDegree_pow ..
  have e₁ := (natDegree_add_eq_left_of_natDegree_lt (h₁.trans_eq e.symm)).trans e
  have e₂ := (natDegree_add_eq_left_of_natDegree_lt (h₂.trans_eq e₁.symm)).trans e₁
  exact (natDegree_add_eq_left_of_natDegree_lt (h₃.trans_eq e₂.symm)).trans e₂

theorem Cubic.trailing {f : Cubic} (hs : f.simpleRoots) {A B : ℚ[X]} (u : ℚ)
    (ha : A ≠ 0) (hb : B ≠ 0) (h : A.natDegree < B.natDegree) :
    A.natDegree + 2*B.natDegree ≤ (f.form (A+C u*B) B).natDegree := by
  let U := A^3 + C (3*u+f.a)*A^2*B
  let V := C (3*u^2+2*f.a*u+f.b)*(A*B^2)
  have h₁ : U.natDegree < A.natDegree + 2*B.natDegree := by
    refine lt_of_le_of_lt (natDegree_add_le ..) (max_lt ?_ ?_)
    · rw [natDegree_pow]; omega
    refine lt_of_le_of_lt natDegree_mul_le ?_
    have h₀ := natDegree_C_mul_le (3*u+f.a) (A^2)
    rw [natDegree_pow] at h₀
    omega
  rw [f.shift]
  change _ ≤ (U+V+C (f.form u 1)*B^3).natDegree
  by_cases hx : f.form u 1 = 0
  · have hv : V.natDegree = A.natDegree + 2*B.natDegree := by
      unfold V
      rw [natDegree_C_mul (hs _ hx),natDegree_mul ha (pow_ne_zero _ hb),natDegree_pow]
    rw [hx,map_zero,zero_mul,add_zero,natDegree_add_eq_right_of_natDegree_lt
        (h₁.trans_eq hv.symm),hv]
  · have hv : V.natDegree ≤ A.natDegree + 2*B.natDegree :=
      (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (by rw [natDegree_pow]))
    have hk := natDegree_add_le_of_degree_le h₁.le hv
    have he : (C (f.form u 1)*B^3).natDegree = 3*B.natDegree := by
      rw [natDegree_C_mul hx,natDegree_pow]
    rw [natDegree_add_eq_right_of_natDegree_lt (lt_of_le_of_lt hk (by rw [he]; omega)),he]
    omega

theorem shift_lower {A B : ℚ[X]} (hd : A.natDegree ≤ B.natDegree)
    (hb : B ≠ 0) (hw : W A B ≠ 0) :
    ∃ u : ℚ, (A-C u*B).natDegree < B.natDegree := by
  let u := A.coeff B.natDegree / B.leadingCoeff
  refine ⟨u, ?_⟩
  have h₀ : (A-C u*B).coeff B.natDegree = 0 := by
    rw [coeff_sub,coeff_C_mul,coeff_natDegree]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hb)).symm
  have hle := (natDegree_sub_le A (C u*B)).trans (max_le hd (natDegree_C_mul_le u B))
  refine lt_of_le_of_ne hle ?_
  intro h
  have he : (A-C u*B).leadingCoeff = 0 := by
    rw [← coeff_natDegree,h,h₀]
  rw [← W_shift _ _ u,leadingCoeff_eq_zero.mp he] at hw
  simp [W] at hw

end BeyondBox.TwistRank
