module

public import BeyondBox.ArithmeticChart.Order
public import BeyondBox.ArithmeticChart.Cost
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Height bounds for a common order and for evaluations of all tests
-/

@[expose] public section

noncomputable section

open Finset Module BeyondBox.Specialization
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {σ : Type*} {L : Type*} [Field L] [Algebra ℚ L]
  {M n b d N : ℕ} {x y : L}

/-- An algebraic integer bounded at every archimedean place. -/
structure Limited (M b : ℕ) (x : L) : Prop where
  integral : IsIntegral ℤ x
  size : ∀ τ : L →ₐ[ℚ] ℂ, ‖τ x‖ ≤ (M:ℝ)^b

namespace Limited

theorem mono (h : Limited M b x) (hM : 2 ≤ M) (he : b ≤ d) : Limited M d x :=
  ⟨h.integral,fun τ => (h.size τ).trans (pow_le_pow_right₀ (by exact_mod_cast
    (show 1 ≤ M by omega)) he)⟩

theorem nat {a : ℕ} (ha : a ≤ M^b) : Limited M b (a:L) := by
  refine ⟨isIntegral_natCast _,fun τ => ?_⟩
  rw [map_natCast,Complex.norm_natCast]
  exact_mod_cast ha

theorem int {a : ℤ} (ha : a.natAbs ≤ M^b) : Limited M b (a:L) := by
  refine ⟨isIntegral_intCast _,fun τ => ?_⟩
  rw [map_intCast,norm_int]
  exact_mod_cast ha

theorem mul (hx : Limited M b x) (hy : Limited M d y) : Limited M (b+d) (x*y) := by
  refine ⟨hx.integral.mul hy.integral,fun τ => ?_⟩
  rw [map_mul,norm_mul,pow_add]
  exact mul_le_mul (hx.size τ) (hy.size τ) (norm_nonneg _) (by positivity)

theorem pow (hx : Limited M b x) (d : ℕ) : Limited M (b*d) (x^d) := by
  refine ⟨hx.integral.pow d,fun τ => ?_⟩
  rw [map_pow,norm_pow,pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx.size τ) d

theorem add (hM : 2 ≤ M) (hx : Limited M b x) (hy : Limited M b y) :
    Limited M (b+1) (x+y) := by
  refine ⟨hx.integral.add hy.integral,fun τ => ?_⟩
  rw [map_add,pow_succ]
  refine (norm_add_le _ _).trans ((add_le_add (hx.size τ) (hy.size τ)).trans ?_)
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hM) (by positivity)

end Limited

/-- The field and common denominator are fixed before the conditions to
invert are specified. The tuple jointly distinguishes its field embeddings. -/
structure Sized [FiniteDimensional ℚ L] (y : σ → L) (M n b N : ℕ) : Prop where
  degree : finrank ℚ L ≤ n
  separates : ∀ τ υ : L →ₐ[ℚ] ℂ, (∀ j, τ (y j) = υ (y j)) → τ = υ
  pos : 0 < N
  bound : N ≤ M^b
  entry : ∀ j, Limited M b ((N:L) * y j)

def Controlled (x : σ → (AlgebraicClosure ℚ)) (M n b : ℕ) : Prop :=
  ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), ∃ _ : FiniteDimensional ℚ K,
    ∃ (y : σ → K) (N : ℕ), Sized y M n b N ∧ x = (algebraMap K (AlgebraicClosure ℚ)) ∘ y

variable [FiniteDimensional ℚ L] {y : σ → L}

theorem Sized.cleared (h : Sized y M n b N) (hM : 2 ≤ M) {P : Form σ}
    (hc : Cost M d P) : Limited M ((b+1)*d) ((N:L)^d * evaluate y P) := by
  have hN : Limited M b (N:L) := Limited.nat h.bound
  induction hc with
  | @const d a ha =>
    rw [evaluate,MvPolynomial.eval₂Hom_C,Int.coe_castRingHom,add_mul,one_mul]
    exact (hN.pow d).mul (.int ha)
  | @add d f g _ _ ih ik =>
    rw [map_add,pow_succ',mul_assoc,mul_add ((N:L)^d),show (b+1)*(d+1) = b + ((b+1)*d+1) by ring]
    exact hN.mul (.add hM ih ik)
  | @var d f _ j ih =>
    simp only [map_mul,evaluate,MvPolynomial.eval₂Hom_X']
    rw [pow_succ,mul_mul_mul_comm,mul_add,mul_one]
    exact ih.mul ((h.entry j).mono hM (Nat.le_succ _))

/-- Both the coefficient and denominator bounds for the point.
This exponent never uses the degrees of the selected tests. -/
def orderExp (b n : ℕ) := max ((b+2+1)*n) (discrExp (b+2) n+b)

theorem Sized.order [Fintype σ] (h : Sized y M n b N)
    (hM : 2 ≤ M) (hn : n^2 < M) (hs : Fintype.card σ ≤ M) :
    ∃ (f : Polynomial ℤ) (D : ℕ), 0 < D ∧ D ≤ M^orderExp b n ∧ f.Monic ∧
      0 < f.natDegree ∧ f.natDegree ≤ n ∧
      (∀ j < f.natDegree, (f.coeff j).natAbs ≤ M^orderExp b n) ∧
      ∃ (w : σ → Model f D) (g : Model f D →+* L), Function.Injective g ∧ g ∘ w = y := by
  let := characteristic L
  let z (i : σ) := (N:L)*y i
  have hz (τ υ : L →ₐ[ℚ] ℂ) (hh : ∀ j, τ (z j) = υ (z j)) : τ = υ := by
    apply h.separates τ υ
    intro j
    have ht := hh j
    simp only [z,map_mul,map_natCast] at ht
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr h.pos.ne') ht
  obtain ⟨B,hi,hb⟩ := primitive z hz ((Nat.pow_le_pow_left h.degree 2).trans_lt hn) hs
    (fun j => (h.entry j).integral) (fun j => (h.entry j).size)
  obtain ⟨d,hd,hd',ha⟩ := denominator hM h.degree B hi hb
  obtain ⟨g,hg,hw⟩ := model_embedding hi (Nat.mul_pos hd h.pos)
  have hle : 1 ≤ M := by omega
  refine ⟨minpoly ℤ B.gen,d*N,Nat.mul_pos hd h.pos,?_,minpoly.monic hi,minpoly.natDegree_pos hi,
    (integral_degree hi).trans h.degree,fun j _ => ?_,?_⟩
  · refine (Nat.mul_le_mul hd' h.bound).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hle (le_max_right _ _)
  · exact (integer_bound hM h.degree hi hb j).trans (pow_le_pow_right₀ hle (le_max_left _ _))
  · choose w he using fun i => hw (y i) (by
      rw [Nat.cast_mul,mul_assoc]
      exact ha _ (h.entry i).integral)
    exact ⟨w,g,hg,funext he⟩

end BeyondBox.ArithmeticChart
