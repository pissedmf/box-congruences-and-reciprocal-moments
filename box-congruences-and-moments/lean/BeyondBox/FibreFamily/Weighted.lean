module

public import BeyondBox.Size.Equation
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Changing the scale of a two-variable equation and its gradient
-/

@[expose] public section

noncomputable section

open MvPolynomial BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {F L : Type} [CommRing F] [CommRing L]

def weighted (σ : F →+* F) (a : F) : Plane F →+* Plane F :=
  eval₂Hom (C.comp σ) (fun j => C a * X j)

namespace weighted

variable (σ : F →+* F) (a : F)

theorem monomial_image (e : Fin 2 →₀ ℕ) (c : F) :
    weighted σ a (monomial e c) = monomial e (σ c * a^(e 0+e 1)) := by
  rw [weighted,eval₂Hom_monomial,monomial_eq,RingHom.comp_apply]
  rw [Finsupp.prod_pow,Finsupp.prod_pow]
  simp only [Fin.prod_univ_two,mul_pow,pow_add,map_mul,map_pow]
  ring

theorem coefficient (P : Plane F) (e : Fin 2 →₀ ℕ) :
    (weighted σ a P).coeff e = σ (P.coeff e) * a^(e 0+e 1) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,AddMonoidAlgebra.coeff_add,add_apply,hp,hq,add_mul]
  | monomial n b =>
    rw [monomial_image,coeff_monomial,coeff_monomial]
    split
    · rename_i h
      rw [h]
    rw [map_zero,zero_mul]

theorem degree (P : Plane F) (u : F) :
    (C u * weighted σ a P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_le_of_support_subset
  intro e he
  rw [mem_support_iff,coeff_C_mul,coefficient] at he
  rw [mem_support_iff]
  intro hn
  exact he (by rw [hn,map_zero,zero_mul,mul_zero])

theorem derivative (P : Plane F) (j) :
    pderiv j (weighted σ a P) = C a * weighted σ a (pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [weighted]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add,mul_add]
  | mul_X p i hp =>
    have h : weighted σ a (X i) = C a * X i := eval₂Hom_X' _ _ _
    rw [map_mul,h,pderiv_mul,hp,pderiv_C_mul,pderiv_mul,map_add,map_mul,map_mul,h]
    by_cases he : i = j
    · subst i
      simp
      ring
    simp [pderiv_X_of_ne he]
    ring

theorem evaluate (P : Plane F) (φ : F →+* L) (τ : L →+* L)
    (hφ : ∀ x, φ (σ x) = τ (φ x)) (f g : Fin 2 → L)
    (h : ∀ i, φ a * g i = τ (f i)) :
    eval₂Hom φ g (weighted σ a P) = τ (eval₂Hom φ f P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [weighted,eval₂Hom_C,RingHom.comp_apply,eval₂Hom_C,eval₂Hom_C,hφ]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p i hp =>
    have hh : weighted σ a (X i) = C a * X i := eval₂Hom_X' _ _ _
    rw [map_mul,map_mul,hp,hh,map_mul,eval₂Hom_C,eval₂Hom_X',h,map_mul,map_mul,eval₂Hom_X']

end weighted

end BeyondBox.FibreFamily
