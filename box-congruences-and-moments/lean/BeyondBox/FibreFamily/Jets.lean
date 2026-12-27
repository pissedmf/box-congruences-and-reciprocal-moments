module

public import BeyondBox.FibreFamily.Contact
public import BeyondBox.FibreFamily.RationalField
public import BeyondBox.Size.Admissible
public import BeyondBox.Series.Recurrence

/-!
# Exact finite orders and coefficient bounds for all derivatives
-/

@[expose] public section

noncomputable section

open Finset Filter Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size BeyondBox.Jacobian BeyondBox.Jet
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {A : Subfield K}
  {z r : K} {m b d : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m}
  {a t w : ℝ} {p : K[X]}

theorem GaussField.realOrders (G : GaussField D A z) : Series.RealOrders D := by
  let := (aeval z : Polynomial A →ₐ[A] K).toRingHom.toAlgebra
  have : IsFractionRing (Polynomial A) K := G.fraction
  intro x hx
  obtain ⟨f,g,hg,he⟩ := IsFractionRing.div_surjective (Polynomial A) x
  have he' : aeval z f / aeval z g = x := he
  have hf : f ≠ 0 := by
    intro hf
    rw [hf,map_zero,zero_div] at he'
    exact hx he'.symm
  obtain ⟨u,hu⟩ := G.finite f hf
  obtain ⟨v,hv⟩ := G.finite g (mem_nonZeroDivisors_iff_ne_zero.mp hg)
  rw [← he',div_eq_mul_inv]
  exact ⟨_,hu.mul hv.inv⟩

/-- A lower floor together with the inclined bound on the full
Laurent numerator after clearing poles. -/
def Bounds (D : Scale K) (A : Subfield K) (p : K[X]) (a t w : ℝ) : Prop :=
  ∀ i, p.coeff i ∈ A ∧ D.high (p.coeff i) (-a) ∧
    D.high (p.coeff i) (i*t-a-w)

theorem Bounds.vary {B : Derivation ℤ K K} {S : Set K}
    (h : Bounds D A p a t w) (hb : Allowed D A z S B) :
    Bounds D A (Jacobian.vary B p) a t w := fun i =>
  ⟨hb.ground _ (h i).1,hb.good _ _ (h i).2.1,hb.good _ _ (h i).2.2⟩

theorem Bounds.scale (h : Bounds D A p a t w) {x : K}
    (hx : x ∈ A) (hu : D.high x 0) : Bounds D A (C x * p) a t w := by
  intro i
  rw [coeff_C_mul]
  exact ⟨A.mul_mem hx (h i).1,D.lower (D.mul hu (h i).2.1) (by simp),
    D.lower (D.mul hu (h i).2.2) (by simp)⟩

theorem Motion.nonnegative {α : ℝ} (M : Motion R α) : 0 ≤ α := by
  rw [← M.weight]
  exact mul_nonneg (Nat.cast_nonneg _) R.nonneg

theorem Contact.bounds (C : Contact R γ d b) (j : Fin 2) :
    Bounds D A ((C.cleared z).f j) (b*(1/(m:ℝ))) (1/(m:ℝ)) (γ j) := by
  intro i
  let M := C.motion j
  have h₁ := C.lower j i
  have h₂ := M.nonnegative
  have hb : 0 ≤ (b:ℝ)*(1/(m:ℝ)) := by positivity
  have hi : 0 ≤ (i:ℝ)*(1/(m:ℝ)) := by positivity
  change ((C.base j : K[X]) + X^b * M.move).coeff i ∈ A ∧
    D.high (((C.base j : K[X]) + X^b * M.move).coeff i) _ ∧
    D.high (((C.base j : K[X]) + X^b * M.move).coeff i) _
  rw [coeff_add,coeff_X_pow_mul']
  split
  · rename_i h
    refine ⟨A.add_mem (C.ground _ _) (M.integral_move.mem _),
      D.add (D.lower h₁ (by linarith)) (D.lower (M.integral_move.high _) (by linarith)),
      D.add (D.lower h₁ (by linarith)) (D.lower (M.bound (i-b)) ?_)⟩
    rw [Nat.cast_sub h]
    linarith
  rw [add_zero]
  exact ⟨C.ground _ _,D.lower h₁ (by linarith),D.lower h₁ (by linarith)⟩

theorem Contact.derivatives (C : Contact R γ d b) (j : Fin 2)
    {B : Derivation ℤ K K} {S : Set K} (hB : Allowed D A z S B)
    (hz : z ≠ 0) (n : ℕ) :
    ∃ p : K[X], Bounds D A p (b*(1/(m:ℝ))) (1/(m:ℝ)) (γ j) ∧
      jet B n ((C.cleared z).point j) = p.eval z / z^b := by
  induction n with
  | zero =>
    refine ⟨_,C.bounds (z := z) j,?_⟩
    rw [Jet.base,Equation.point,Equation.f,eval_add,eval_mul,eval_pow,eval_X,add_div,
      show (C.cleared z).b = b from rfl,mul_div_cancel_left₀ _ (pow_ne_zero b hz)]
  | succ n ih =>
    obtain ⟨p,hp,he⟩ := ih
    refine ⟨_,hp.vary hB,?_⟩
    rw [step,he,div_eq_mul_inv,Derivation.leibniz,evaluate _ hB.fixed,
      Derivation.leibniz_inv,Derivation.leibniz_pow,hB.fixed]
    simp [div_eq_mul_inv,mul_comm]

end BeyondBox.FibreFamily
