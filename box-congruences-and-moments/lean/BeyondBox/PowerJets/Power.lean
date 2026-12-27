module

public import BeyondBox.PowerJets.Locus
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Basic.Complex.Basic

/-!
# The Davidson–Wooley input at the critical number of variables
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.PowerJets

variable {t n : ℕ} {k : Fin t → ℕ}

/-- The diagonal morphism, with its coefficients specified separately from
the list of exponents. Rational coefficients suffice. -/
def diagonal (k : Fin t → ℕ) (a : Fin n → ℚ) (j : Fin t) : Form (Fin n) :=
  ∑ i, C (a i) * X i ^ k j

def consecutive (k : Fin t → ℕ) : Prop := ∀ j, k j = j.val + 1

/-- External input. The jet-flatness consequences of Theorems 1.8 and
1.9(ii) of Davidson–Wooley, restricted to exactly `K = ∑ k j` variables. -/
structure DavidsonWooley (k : Fin t → ℕ) : Prop where
  theorem18 : 0 < t → (∀ j, 0 < k j) → StrictMono k → ¬consecutive k →
    ∀ a : Fin (∑ j, k j) → ℚ, (∀ i, a i ≠ 0) → FlatJets ℂ (diagonal k a)
  theorem19ii : 0 < t → (∀ j, 0 < k j) → StrictMono k → consecutive k →
    ∀ a : Fin (∑ j, k j) → ℚ, (∀ i, a i ≠ 0) → (∑ i, a i) ≠ 0 →
      FlatJets ℂ (diagonal k a)

def powers (k : Fin t → ℕ) : Fin t → Form (Fin (∑ j, k j)) :=
  diagonal k fun _ => 1

def product (k : Fin t → ℕ) : Form (Fin (∑ j, k j)) := ∏ j, powers k j

theorem ones_sum_ne (ht : 0 < t) (hk : ∀ j, 0 < k j) :
    (∑ _ : Fin (∑ j, k j), (1 : ℚ)) ≠ 0 := by
  have hK : 0 < ∑ j, k j :=
    Finset.sum_pos (fun j _ => hk j) ⟨⟨0,ht⟩,mem_univ _⟩
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact Nat.cast_ne_zero.mpr hK.ne'

theorem powers_flat (dw : DavidsonWooley k) (ht : 0 < t) (hk : ∀ j, 0 < k j)
    (hs : StrictMono k) : FlatJets ℂ (powers k) := by
  by_cases h : consecutive k
  · exact dw.theorem19ii ht hk hs h (fun _ => 1) (fun _ => one_ne_zero) (ones_sum_ne ht hk)
  · exact dw.theorem18 ht hk hs h (fun _ => 1) (fun _ => one_ne_zero)

theorem product_homogeneous (k : Fin t → ℕ) :
    (product k).IsHomogeneous (Fintype.card (Fin (∑ j, k j))) := by
  rw [Fintype.card_fin]
  exact IsHomogeneous.prod univ (powers k) k fun j _ =>
    IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X_pow _ _ _

theorem product_ne (ht : 0 < t) (hk : ∀ j, 0 < k j) : product k ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j _ hj
  apply ones_sum_ne ht hk
  simpa [powers, diagonal] using congrArg (eval (fun _ => (1 : ℚ))) hj

theorem product_along {L : Type} [Field L] [CharZero L] (k : Fin t → ℕ)
    (f : Fin (∑ j, k j) → Polynomial L) :
    along f (product k) = ∏ j, ∑ i, f i ^ k j := by
  simp [along, product, powers, diagonal]

end BeyondBox.PowerJets
