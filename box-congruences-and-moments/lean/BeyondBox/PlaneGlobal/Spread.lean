module

public import BeyondBox.FibreFamily.Weighted

/-!
# Polynomial equations for a diagonal dilation over the affine line
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.PlaneGlobal

open scoped Polynomial

variable {k R ι : Type} [Field k] [CommRing R]

def cost (w : ι → ℕ) (e : ι →₀ ℕ) := ∑ i ∈ e.support, w i * e i

def top (w : ι → ℕ) (P : MvPolynomial ι k) := P.support.sup (cost w)

def spread (w : ι → ℕ) (P : MvPolynomial ι k) : MvPolynomial ι k[X] :=
  ∑ e ∈ P.support, monomial e
    (Polynomial.C (P.coeff e) * Polynomial.X^(top w P - cost w e))

theorem spread_degree (w : ι → ℕ) (P : MvPolynomial ι k) :
    (spread w P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_finsetSum_le
  intro e he
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree he)

theorem spread_eval (w : ι → ℕ) (P : MvPolynomial ι k) (φ : k →+* R)
    (ψ : k[X] →+* R) (t : R) (hc : ∀ a, ψ (Polynomial.C a) = φ a)
    (ht : ψ Polynomial.X = t) (x y : ι → R) (h : ∀ i, y i = t^(w i)*x i) :
    eval₂Hom ψ y (spread w P) = t^(top w P)*eval₂Hom φ x P := by
  rw [spread,map_sum]
  have hp := congrArg (eval₂Hom φ x) P.as_sum
  rw [map_sum] at hp
  rw [hp,mul_sum]
  apply sum_congr rfl
  intro e he
  have hl : cost w e ≤ top w P := le_sup (f := cost w) he
  rw [eval₂Hom_monomial,eval₂Hom_monomial,map_mul,hc,map_pow,ht]
  simp only [Finsupp.prod,h,mul_pow,prod_mul_distrib,← pow_mul,prod_pow_eq_pow_sum]
  rw [show (∑ i ∈ e.support, w i * e i) = cost w e from rfl]
  rw [show t^(top w P) = t^(top w P-cost w e)*t^(cost w e) by
    rw [← pow_add,Nat.sub_add_cancel hl]]
  ring

def down {K : Type} [Field K] (t : K) (w : ι → ℕ) (y : ι → K) :=
  fun i => (t^(w i))⁻¹ * y i

theorem spread_iff {K : Type} [Field K] (φ : k →+* K) {t : K} (ht : t ≠ 0)
    (w : ι → ℕ) (y : ι → K) (P : MvPolynomial ι k) :
    eval₂Hom (Polynomial.eval₂RingHom φ t) y (spread w P) = 0 ↔
      eval₂Hom φ (down t w y) P = 0 := by
  rw [spread_eval w P φ _ t (fun _ => Polynomial.eval₂_C ..) (Polynomial.eval₂_X ..)
    (down t w y) y (fun i => (mul_inv_cancel_left₀ (pow_ne_zero (w i) ht) _).symm)]
  exact mul_eq_zero.trans (or_iff_right (pow_ne_zero _ ht))

end BeyondBox.PlaneGlobal
