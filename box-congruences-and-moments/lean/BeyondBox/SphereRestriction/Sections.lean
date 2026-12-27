module

public import BeyondBox.SphereRestriction.Polynomial
public import BeyondBox.SphereBands.Proper

/-!
# Bihomogeneous sections of the polynomial measurement incidence
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

open SphereBands MvPolynomial

variable {b t : ℕ}

def representative (w : Parameters 1 (coeffDim b)) : Coeff b := fun i => w (0,i)

/-- Evaluation of a universal ternary form at one site of a tuple. -/
def siteForm (b : ℕ) (p : Fin t) : MvPolynomial (Variables 3 1 (coeffDim b) t) ℚ :=
  ∑ i, X (Sum.inr (0,i)) * ∏ j, X (Sum.inl (p,j)) ^ (exponent b i).val j

def localValue {R : Type*} [CommRing R] (w : Fin (coeffDim b) → R) (y : Fin 3 → R) : R :=
  ∑ i, w i * ∏ j, y j ^ (exponent b i).val j

lemma localValue_real (c : Coeff b) (x : Point) :
    localValue c x = eval x (polynomial c) := (eval_polynomial c x).symm

theorem eval_siteForm (p : Fin t) (x : Fin t → Fin 3 → ℂ)
    (w : Fin 1 × Fin (coeffDim b) → ℂ) :
    aeval (join (Function.uncurry x) w) (siteForm b p) = localValue (fun i => w (0,i)) (x p) := by
  simp [siteForm, localValue, join, Function.uncurry]

lemma localValue_scale {R : Type*} [CommRing R]
    (w : Fin (coeffDim b) → R) (y : Fin 3 → R) (r s : R) :
    localValue (fun i => s * w i) (fun j => r * y j) = s * r^b * localValue w y := by
  unfold localValue
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, (exponent b i).property]
  ring

/-- The simultaneous scaling law of bidegree (b,1). -/
theorem pair_scale (p q : Fin t) (x : Fin t → Fin 3 → ℂ)
    (w : Fin 1 × Fin (coeffDim b) → ℂ) (r s : ℂ) :
    aeval (join (Function.uncurry (fun i j => r * x i j)) (fun k => s * w k))
      (siteForm b p - siteForm b q) =
      s * r ^ b * aeval (join (Function.uncurry x) w) (siteForm b p - siteForm b q) := by
  simp only [map_sub, eval_siteForm, localValue_scale, mul_sub]

private def pureIndex (b : ℕ) : Fin (coeffDim b) :=
  (exponent b).symm ⟨fun j => if j = 0 then b else 0, by simp⟩

private lemma pure_eval (b : ℕ) (x : Fin 3 → ℂ) :
    localValue (fun i => if i = pureIndex b then 1 else 0) x = x 0 ^ b := by
  simp only [localValue, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  unfold pureIndex
  rw [Equiv.apply_symm_apply, prod_eq_single 0]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- A principal open on which a specific difference is nonzero. This open
is nonempty even when no assertion is made about critical values. -/
def pairSection (hb : 1 ≤ b) (p q : Fin t) (hp : p ≠ q) : ProductForm 3 1 (coeffDim b) t where
  P := siteForm b p - siteForm b q
  dimension := le_rfl
  weight := b
  homogeneous x w r := by simpa using pair_scale p q x w r 1
  proper := by
    let basis (j : Fin 3) (k : Fin 3) : ℂ := if k = j then 1 else 0
    let x (i : Fin t) := basis (if i = p then 0 else 1)
    let w (i : Fin 1 × Fin (coeffDim b)) : ℂ := if i.2 = pureIndex b then 1 else 0
    refine ⟨1,x,w,?_,?_⟩
    · intro i
      change ∑ j, x i j ^ 2 = 1
      simp [x, basis, ite_pow]
    rw [map_sub, eval_siteForm, eval_siteForm]
    change localValue (fun i => if i = pureIndex b then 1 else 0) (x p) -
      localValue (fun i => if i = pureIndex b then 1 else 0) (x q) ≠ 0
    rw [pure_eval, pure_eval]
    simp [x, basis, hp.symm, zero_pow (show b ≠ 0 by omega)]

/-- Real evaluation on integer representative coordinates. -/
def rawValue (w : Parameters 1 (coeffDim b)) (x : Fin 3 → ℤ) : ℝ :=
  eval (fun j => (x j : ℝ)) (polynomial (representative w))

lemma pairSection_value (hb : 1 ≤ b) (p q : Fin t) (hp : p ≠ q)
    (X : Fin t → Fin 3 → ℤ) (w : Parameters 1 (coeffDim b)) :
    (pairSection hb p q hp).value X w =
      ((rawValue w (X p) - rawValue w (X q) : ℝ) : ℂ) := by
  change aeval (join (Function.uncurry (fun i j => (X i j : ℂ))) (fun k => (w k : ℂ)))
    (siteForm b p - siteForm b q) = _
  rw [map_sub, eval_siteForm, eval_siteForm]
  simp [rawValue, eval_polynomial, representative, localValue]

end BeyondBox.SphereRestriction
