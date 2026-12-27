module

public import BeyondBox.FibreFamily.Motion
public import BeyondBox.Size.Bands

/-!
# Stability of the gradient under frozen displacements
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {A : Subfield K}
  {z r : K} {m : ℕ} {γ : Fin 2 → ℝ}

theorem eval_congruent {R : Type} [CommRing R] (φ : R →+* K[X])
    (P : Plane R) (f g : Fin 2 → K[X]) (a : K[X])
    (h : ∀ i, a ∣ f i - g i) :
    a ∣ MvPolynomial.eval₂Hom φ f P - MvPolynomial.eval₂Hom φ g P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hP hQ
  | mul_X P i hP =>
    rw [map_mul,map_mul,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X']
    convert dvd_add (dvd_mul_of_dvd_right (h i) (MvPolynomial.eval₂Hom φ f P))
      (dvd_mul_of_dvd_left hP (g i)) using 1
    ring

/-- All polynomials fixed when the scaling root is held fixed. -/
def fixed (r : K) : Subring K[X] where
  carrier := {f | ∀ B : Derivation ℤ K K, B r = 0 → vary B f = 0}
  zero_mem' _ _ := map_zero _
  one_mem' B _ := (vary B).map_one_eq_zero
  add_mem' hx hy B h := by rw [map_add,hx B h,hy B h,add_zero]
  neg_mem' hx B h := by rw [map_neg,hx B h,neg_zero]
  mul_mem' hx hy B h := by rw [Derivation.leibniz,hx B h,hy B h,smul_zero,smul_zero,add_zero]

/-- The geometric input is in the pole-cleared polynomial coordinates.
The first-order witness is tested at the original, unmoved point. -/
structure Contact (R : Root D A r m) (γ : Fin 2 → ℝ) (d b : ℕ) where
  l : ℕ
  freeze : d*b < l
  equation : Plane (fixed r)
  base : Fin 2 → fixed r
  degree : ∀ j, ((base j : K[X])).natDegree ≤ b+2*m
  ground : ∀ j i, (base j : K[X]).coeff i ∈ A
  lower : ∀ j i, D.high ((base j : K[X]).coeff i) ((i:ℝ)*(1/m) - b*(1/m))
  motion : ∀ j, Motion R (γ j)
  starts : ∀ j, X^l ∣ (motion j).table
  witness : ∃ j, ¬ X^((d+1)*b+1) ∣ MvPolynomial.eval₂Hom (fixed r).subtype
    (fun i => (base i : K[X])) (MvPolynomial.pderiv j equation)
  order : X^(m+(d+1)*b) ∣ MvPolynomial.eval₂Hom (fixed r).subtype
    (fun i => (base i : K[X]) + X^b * (motion i).move) equation

namespace Contact

variable {R : Root D A r m} {d b : ℕ} (C : Contact R γ d b)

def cleared (z : K) : Equation D A z (insert r (insert r ∅)) where
  R := fixed r
  stable B h f := f.property B (h.kills _ (Set.mem_insert _ _))
  G := C.equation
  base := C.base
  move j := (C.motion j).move
  b := b
  n := m-b
  e := (d+1)*b
  slope := 1/(m:ℝ)
  weight := γ
  nonneg := by positivity
  bound j := (C.motion j).bound

theorem fits : (C.cleared z).fits b (2*m) :=
  ⟨le_rfl,fun j => ⟨⟨C.degree j,C.ground j⟩,
    (C.motion j).bounded_move,(C.motion j).integral_move.mem⟩⟩

theorem gradient :
    ∃ j, ¬ X^((d+1)*b+1) ∣ (C.cleared z).grad j := by
  obtain ⟨j,hj⟩ := C.witness
  refine ⟨j,fun he => hj ?_⟩
  have hh := eval_congruent (fixed r).subtype (MvPolynomial.pderiv j C.equation)
    (C.cleared z).f (fun i => (C.base i : K[X])) (X^((d+1)*b+1)) (by
      intro i
      change _ ∣ (C.base i : K[X]) + X^b * (C.motion i).move - (C.base i : K[X])
      rw [add_sub_cancel_left]
      refine dvd_trans (pow_dvd_pow X (show (d+1)*b+1 ≤ b+C.l by
        rw [Nat.add_mul,one_mul]
        have := C.freeze
        omega)) ?_
      rw [pow_add]
      exact mul_dvd_mul dvd_rfl ((C.motion i).frozen (C.starts i)))
  exact (dvd_sub_right he).mp hh

theorem valid {δ : ℝ} (hb : b ≤ m)
    (h : δ ≤ ((m-b:ℕ):ℝ)*(1/(m:ℝ)) - (γ 0+γ 1)) :
    (C.cleared z).contact δ := by
  refine ⟨?_,?_,h⟩
  · change X^(b+(m-b+(d+1)*b)) ∣ _
    rw [← add_assoc,Nat.add_sub_of_le hb]
    exact C.order
  obtain ⟨j,hj⟩ := C.gradient (z := z)
  fin_cases j
  · exact Or.inl hj
  · exact Or.inr hj

end Contact

end BeyondBox.FibreFamily
