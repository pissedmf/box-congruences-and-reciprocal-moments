module

public import BeyondBox.SphereBands.Families
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Ternary forms, intrinsic Hessians and bounded measurements
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

section

open SphereBands MvPolynomial

/-- Dimension of the coefficient vector of a ternary form. -/
def coeffDim (b : ℕ) : ℕ := Nat.choose (b + 2) 2

lemma coeffDim_eq (b : ℕ) :
    Fintype.card (Sym (Fin 3) b) = coeffDim b := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, show 3 + b - 1 = b + 2 by omega]
  exact Nat.choose_symm_add

/-- Enumerate all degree-`b` monomials, without duplicates. -/
def exponent (b : ℕ) : Fin (coeffDim b) ≃ {u : Fin 3 → ℕ // ∑ j, u j = b} :=
  (Fintype.equivFinOfCardEq (coeffDim_eq b)).symm.trans
    (Sym.equivNatSumOfFintype (Fin 3) b)

abbrev Coeff (b : ℕ) := Fin (coeffDim b) → ℝ
abbrev Point := Fin 3 → ℝ
abbrev Poly := MvPolynomial (Fin 3) ℝ

variable {b : ℕ}

def basisMonomial (b : ℕ) (i : Fin (coeffDim b)) : Poly :=
  ∏ j, X j ^ (exponent b i).val j

/-- The homogeneous polynomial with the prescribed real coefficients. -/
def polynomial (c : Coeff b) : Poly := ∑ i, C (c i) * basisMonomial b i

lemma eval_polynomial (c : Coeff b) (x : Point) :
    eval x (polynomial c) = ∑ i, c i * ∏ j, x j ^ (exponent b i).val j := by
  simp [polynomial, basisMonomial]

/-- The coefficient-linear evaluation map divided by the natural width. -/
def monomialMap (b : ℕ) : Measurement 3 (coeffDim b) :=
  fun R n i => (∏ j, (n j : ℝ) ^ (exponent b i).val j) / R^(b-1)

lemma measured_polynomial (c : Coeff b) (R : ℝ) (n : Fin 3 → ℤ) :
    Measured (monomialMap b) R c n = eval (fun j => (n j : ℝ)) (polynomial c) / R^(b-1) := by
  simp only [Measured, monomialMap, eval_polynomial, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

theorem bounded_monomialMap (hb : 1 ≤ b) : BoundedMeasurement (monomialMap b) := by
  intro R hR x hx i
  have hr : 0 < R := by linarith
  have hj (j : Fin 3) : |(x j : ℝ)| ≤ R := by
    have h := single_le_sum (f := fun k => (x k : ℝ)^2)
      (fun _ _ => sq_nonneg _) (mem_univ j)
    rw [show ∑ k, (x k : ℝ)^2 = R^2 from hx] at h
    nlinarith [sq_abs (x j : ℝ)]
  unfold monomialMap
  rw [abs_div, abs_of_pos (pow_pos hr _), div_le_iff₀ (by positivity),
    Finset.abs_prod, ← pow_succ', Nat.sub_add_cancel hb]
  calc
    _ ≤ ∏ j, R ^ (exponent b i).val j := by
      refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hj j) _
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, (exponent b i).property]

/-- Statement of the polynomial band problem, uniformly in the real coefficient
family and with no integrality assumption on the radius or centre. -/
def PolynomialBand (S : Set (Coeff b)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ (R H a : ℝ) (c : Coeff b) (A : Finset (Fin 3 → ℤ)),
    2 ≤ R → 0 ≤ H → c ∈ S →
    (∀ n ∈ A, (∑ j, (n j : ℝ)^2) = R^2 ∧
      |eval (fun j => (n j : ℝ)) (polynomial c) - a| ≤ H * R^(b-1)) →
    (A.card : ℝ) ≤ C * (1 + H) * R ^ ε

theorem polynomialBand_of_full {S : Set (Coeff b)}
    (h : FullMeasurement 3 (coeffDim b) (monomialMap b) S) : PolynomialBand S := by
  intro ε he
  obtain ⟨C, hc, hC⟩ := h ε he
  refine ⟨C, hc, ?_⟩
  intro R H a c A hR hH hs hA
  refine hC R H (a / R^(b-1)) c A hR hH hs ?_
  intro n hn
  refine ⟨(hA n hn).1, ?_⟩
  change |Measured (monomialMap b) R c n - a / R^(b-1)| ≤ H
  have hr : 0 < R := by linarith
  rw [measured_polynomial, ← sub_div, abs_div, abs_of_pos (pow_pos hr _),
    div_le_iff₀ (by positivity)]
  exact (hA n hn).2

end

section

open MvPolynomial

variable {b : ℕ}

/-- The Euclidean unit sphere. -/
abbrev UnitSite := {x : Point // ∑ j, x j ^ 2 = 1}

def dot (x y : Point) : ℝ := ∑ j, x j * y j

/-- Orthogonal projection onto the tangent plane at a unit site. -/
def project (x v : Point) : Point := fun j => v j - dot x v * x j

def gradient (c : Coeff b) (x : Point) : Point :=
  fun j => eval x (pderiv j (polynomial c))

def hessian (c : Coeff b) (x : Point) (i j : Fin 3) : ℝ :=
  eval x (pderiv i (pderiv j (polynomial c)))

def sphereGradient (c : Coeff b) (x : Point) : Point :=
  project x (gradient c x)

/-- The tangent Hessian is the projected ambient Hessian after subtracting
the radial multiplier on the identity. -/
def sphereHessian (c : Coeff b) (x u : Point) : Point :=
  project x (fun i => (∑ j, hessian c x i j * u j) - dot x (gradient c x) * u i)

/-- At no critical point is there a unit tangent vector in the Hessian kernel. -/
def Morse (c : Coeff b) : Prop :=
  ∀ x u : UnitSite, dot x u = 0 → sphereGradient c x = 0 → sphereHessian c x u ≠ 0

lemma gradient_apply (c : Coeff b) (x : Point) (j : Fin 3) :
    gradient c x j = ∑ i, c i * eval x (pderiv j (basisMonomial b i)) := by
  simp [gradient, polynomial]

lemma hessian_apply (c : Coeff b) (x : Point) (j k : Fin 3) :
    hessian c x j k = ∑ i, c i * eval x (pderiv j (pderiv k (basisMonomial b i))) := by
  simp [hessian, polynomial]

lemma zero_not_morse (b : ℕ) : ¬ Morse (0 : Coeff b) := by
  let x : UnitSite := ⟨fun i => if i = 0 then 1 else 0, by simp⟩
  let u : UnitSite := ⟨fun i => if i = 1 then 1 else 0, by simp⟩
  intro h
  refine h x u ?_ ?_ ?_
  · simp [dot, x, u]
  · ext j
    simp [sphereGradient, project, dot, gradient_apply]
  · ext j
    simp [sphereHessian, project, dot, gradient_apply, hessian_apply]

lemma dot_smul (x v : Point) (r : ℝ) : dot x (r • v) = r * dot x v := by
  unfold dot
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => by simp [mul_left_comm]

lemma project_smul (x v : Point) (r : ℝ) : project x (r • v) = r • project x v := by
  ext j
  simp only [project, dot_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma gradient_smul (c : Coeff b) (x : Point) (r : ℝ) :
    gradient (r • c) x = r • gradient c x := by
  ext j
  simp [gradient_apply, Finset.mul_sum, mul_assoc]

lemma sphereHessian_smul (c : Coeff b) (x u : Point) (r : ℝ) :
    sphereHessian (r • c) x u = r • sphereHessian c x u := by
  have h (i j : Fin 3) : hessian (r • c) x i j = r * hessian c x i j := by
    simp [hessian_apply, Finset.mul_sum, mul_assoc]
  unfold sphereHessian
  rw [← project_smul]
  congr 1
  ext i
  simp only [h, gradient_smul, dot_smul, Pi.smul_apply, smul_eq_mul, mul_sub,
    Finset.mul_sum, mul_assoc]

theorem Morse.smul {c : Coeff b} (hc : Morse c) {r : ℝ} (hr : r ≠ 0) : Morse (r • c) := by
  intro x u ht hg hh
  rw [sphereHessian_smul] at hh
  unfold sphereGradient at hg
  rw [gradient_smul, project_smul] at hg
  exact hc x u ht ((smul_eq_zero.mp hg).resolve_left hr) ((smul_eq_zero.mp hh).resolve_left hr)

end

end BeyondBox.SphereRestriction
