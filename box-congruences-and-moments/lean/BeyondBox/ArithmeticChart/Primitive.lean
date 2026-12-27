module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.Minpoly.Finite
public import BeyondBox.Grid.Avoid
public import Mathlib.RingTheory.Discriminant

/-!
# Small generators and minimal polynomials of number fields
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ArithmeticChart

section
open Polynomial Module

theorem norm_int (z : ℤ) : ‖(z : ℂ)‖ = (z.natAbs : ℝ) := by
  rw [Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem linear_product_bound (s : Multiset ℂ) {B : ℝ} (hb : 0 ≤ B)
    (hs : ∀ z ∈ s, ‖z‖ ≤ B) (i : ℕ) :
    ‖((s.map (fun z => X - C z)).prod).coeff i‖ ≤ (1+B)^s.card := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    simp only [Multiset.map_zero,Multiset.prod_zero,Multiset.card_zero,pow_zero,coeff_one]
    split <;> simp
  | cons z s ih =>
    have hz := hs z (Multiset.mem_cons_self _ _)
    have h := ih fun w hw => hs w (Multiset.mem_cons_of_mem hw)
    let P : ℂ[X] := (s.map (fun x => X - C x)).prod
    have hp : ‖(X * P).coeff i‖ ≤ (1+B)^s.card := by
      cases i with
      | zero => rw [coeff_X_mul_zero,norm_zero]; positivity
      | succ j => rw [coeff_X_mul]; exact h j
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,sub_mul,
      coeff_sub,coeff_C_mul,pow_succ',add_mul,one_mul]
    refine (norm_sub_le _ _).trans (add_le_add hp ?_)
    rw [norm_mul]
    exact mul_le_mul hz (h i) (norm_nonneg _) hb

variable {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
  {M b n : ℕ} {x : L}

theorem integral_degree (hx : IsIntegral ℤ x) :
    (minpoly ℤ x).natDegree ≤ finrank ℚ L := by
  have hd := minpoly.natDegree_le (A := ℚ) x
  rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx,
    (minpoly.monic hx).natDegree_map] at hd

theorem integral_constant (hx : IsIntegral ℤ x) (h : x ≠ 0) :
    0 < ((minpoly ℤ x).coeff 0).natAbs := by
  refine Int.natAbs_pos.mpr fun he => ?_
  have hh : (minpoly ℚ x).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero (IsIntegral.of_finite ℚ x) h
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx,coeff_map,he,map_zero] at hh
  exact hh rfl

theorem integer_bound (hM : 2 ≤ M) (hn : finrank ℚ L ≤ n) (hx : IsIntegral ℤ x)
    (hb : ∀ τ : L →ₐ[ℚ] ℂ, ‖τ x‖ ≤ (M : ℝ)^b) (i : ℕ) :
    ((minpoly ℤ x).coeff i).natAbs ≤ M^((b+1)*n) := by
  let P := (minpoly ℚ x).map (algebraMap ℚ ℂ)
  have hm : P.Monic := (minpoly.monic (IsIntegral.of_finite ℚ x)).map _
  have he : P = (minpoly ℤ x).map (algebraMap ℤ ℂ) := by
    unfold P
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx,Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ]
  have hd : P.roots.card ≤ n := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,he,(minpoly.monic hx).natDegree_map]
    exact (integral_degree hx).trans hn
  have hz (z : ℂ) (h : z ∈ P.roots) : ‖z‖ ≤ (M : ℝ)^b := by
    have h₁ : z ∈ (minpoly ℚ x).rootSet ℂ :=
      Multiset.mem_toFinset.mpr h
    rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at h₁
    obtain ⟨τ,rfl⟩ := h₁
    exact hb τ
  have hu := linear_product_bound P.roots (by positivity) hz i
  rw [prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm
    (splits_iff_card_roots.mp (IsAlgClosed.splits _)),he,coeff_map,
    algebraMap_int_eq,Int.coe_castRingHom,norm_int] at hu
  have hM' : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hh : 1 + (M:ℝ)^b ≤ (M:ℝ)^(b+1) := by
    rw [pow_succ]
    nlinarith [one_le_pow₀ (show (1:ℝ) ≤ M by linarith) (n := b)]
  rw [← algebraMap_int_eq,← he] at hu
  have ht : (1+(M:ℝ)^b)^P.roots.card ≤ (M:ℝ)^((b+1)*n) := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hh _).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) hd)
  exact_mod_cast hu.trans ht

end

section
open MvPolynomial Module

variable {σ : Type*} [Fintype σ] {L : Type*} [Field L] [Algebra ℚ L]
  [FiniteDimensional ℚ L] {M n b : ℕ}

/-- The integer grid is larger than the number of ordered pairs of embeddings.
No open-condition polynomial enters the separation problem. -/
theorem separating (y : σ → L)
    (hy : ∀ τ υ : L →ₐ[ℚ] ℂ, (∀ j, τ (y j) = υ (y j)) → τ = υ)
    (hM : (finrank ℚ L)^2 < M) :
    ∃ t : σ → Fin M, Function.Injective fun τ : L →ₐ[ℚ] ℂ =>
      τ (∑ j, ((t j).val : L) * y j) := by
  let I := L →ₐ[ℚ] ℂ
  let e := Fintype.equivFin σ
  let S := (univ : Finset (I × I)).filter (fun z => z.1 ≠ z.2)
  let H (z : I × I) : MvPolynomial (Fin (Fintype.card σ)) ℂ :=
    ∑ j, C (z.1 (y j) - z.2 (y j)) * X (e j)
  have hh (z : I × I) (hz : z ∈ S) : H z ≠ 0 := by
    intro h
    apply (mem_filter.mp hz).2
    apply hy
    intro j
    have ht := congrArg (eval (Pi.single (e j) (1:ℂ))) h
    simpa [H,Pi.single_apply,e.injective.eq_iff,sub_eq_zero] using ht
  have hd : ∑ z ∈ S, (H z).totalDegree < M := by
    have h (z : I × I) : (H z).totalDegree ≤ 1 := by
      refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C,totalDegree_X]
    refine (sum_le_card_nsmul _ _ _ (fun z _ => h z)).trans_lt ?_
    rw [smul_eq_mul,mul_one]
    refine (card_filter_le _ _).trans_lt ?_
    rw [card_univ,Fintype.card_prod,show Fintype.card I = finrank ℚ L from AlgHom.card _ _ _,
      ← sq]
    exact hM
  obtain ⟨t,ht⟩ := Grid.avoid_all S H hh hd
  refine ⟨t ∘ e,fun τ υ h => ?_⟩
  by_contra hn
  apply ht (τ,υ) (mem_filter.mpr ⟨mem_univ _,hn⟩)
  simp only [H,map_sum,map_mul,eval_C,eval_X]
  change τ (∑ j, ((t (e j)).val : L) * y j) =
    υ (∑ j, ((t (e j)).val : L) * y j) at h
  simp only [map_sum,map_mul,map_natCast] at h
  simp_rw [mul_comm (_ - _),mul_sub,sum_sub_distrib,h,sub_self]

theorem primitive (y : σ → L)
    (hy : ∀ τ υ : L →ₐ[ℚ] ℂ, (∀ j, τ (y j) = υ (y j)) → τ = υ)
    (hM : (finrank ℚ L)^2 < M) (hs : Fintype.card σ ≤ M)
    (hi : ∀ i, IsIntegral ℤ (y i)) (hb : ∀ i (τ : L →ₐ[ℚ] ℂ), ‖τ (y i)‖ ≤ (M:ℝ)^b) :
    ∃ B : PowerBasis ℚ L, IsIntegral ℤ B.gen ∧
      ∀ τ : L →ₐ[ℚ] ℂ, ‖τ B.gen‖ ≤ (M:ℝ)^(b+2) := by
  obtain ⟨t,ht⟩ := separating y hy hM
  let z := ∑ j, ((t j).val : L) * y j
  have hz := (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ
    (fun _ => IsAlgClosed.splits _) z).mpr ht
  refine ⟨PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite ℚ z) hz,?_⟩
  rw [PowerBasis.ofAdjoinSimpleEqTop_gen]
  refine ⟨IsIntegral.sum _ (fun j _ => (isIntegral_natCast _).mul (hi j)),fun τ => ?_⟩
  simp only [z,map_sum,map_mul,map_natCast]
  calc
    _ ≤ ∑ _j : σ, (M:ℝ)*(M:ℝ)^b :=
      (norm_sum_le _ _).trans (sum_le_sum fun j _ => by
        rw [norm_mul,Complex.norm_natCast]
        exact mul_le_mul (Nat.cast_le.mpr (t j).isLt.le) (hb j τ) (norm_nonneg _)
          (Nat.cast_nonneg _))
    _ = (Fintype.card σ : ℝ)*(M*(M:ℝ)^b) := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ (M:ℝ)*(M*(M:ℝ)^b) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)
    _ = (M:ℝ)^(b+2) := by ring

end

end BeyondBox.ArithmeticChart
