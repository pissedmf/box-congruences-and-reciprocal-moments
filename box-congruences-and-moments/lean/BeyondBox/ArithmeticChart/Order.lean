module

public import BeyondBox.Specialization.Invert
public import BeyondBox.ArithmeticChart.Primitive

/-!
# Clearing the power-basis denominator by the discriminant
-/

@[expose] public section

noncomputable section

open Finset Module Polynomial BeyondBox.Specialization
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
  {M b n : ℕ} {x : L}

/-- Uniform exponent sufficient for the square of the Vandermonde. -/
def discrExp (b n : ℕ) := (b+1)*2*n*n

theorem discr_bound (hM : 2 ≤ M) (hn : finrank ℚ L ≤ n) (B : PowerBasis ℚ L)
    (hb : ∀ τ : L →ₐ[ℚ] ℂ, ‖τ B.gen‖ ≤ (M:ℝ)^b) :
    ‖algebraMap ℚ ℂ (Algebra.discr ℚ B.basis)‖ ≤ (M:ℝ)^discrExp b n := by
  let e : Fin B.dim ≃ (L →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,AlgHom.card,B.finrank])
  have hM' : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hc : B.dim ≤ n := by rwa [← B.finrank]
  let l := (M:ℝ)^(b+1)
  have hl : 1 ≤ l := one_le_pow₀ (by linarith)
  have hv (i j : Fin B.dim) : ‖e j B.gen - e i B.gen‖ ≤ l := by
    apply (norm_sub_le _ _).trans
    refine (add_le_add (hb _) (hb _)).trans ?_
    unfold l
    rw [pow_succ,← mul_two]
    exact mul_le_mul_of_nonneg_left hM' (by positivity)
  have hp (i : Fin B.dim) : ‖∏ j ∈ Ioi i, (e j B.gen - e i B.gen)^2‖ ≤ (l^2)^n := by
    rw [norm_prod]
    calc
      _ ≤ ∏ _j ∈ Ioi i, l^2 := prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hv i j) _)
      _ = (l^2)^(Ioi i).card := prod_const _
      _ ≤ (l^2)^n := pow_le_pow_right₀ (one_le_pow₀ hl)
        ((card_le_univ _).trans (by rw [Fintype.card_fin]; exact hc))
  rw [Algebra.discr_powerBasis_eq_prod ℚ ℂ B e,norm_prod]
  calc
    _ ≤ ∏ _i : Fin B.dim, (l^2)^n := prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hp i)
    _ = ((l^2)^n)^B.dim := by rw [prod_const,card_univ,Fintype.card_fin]
    _ ≤ ((l^2)^n)^n := pow_le_pow_right₀ (one_le_pow₀ (one_le_pow₀ hl)) hc
    _ = (M:ℝ)^discrExp b n := by rw [discrExp,pow_mul,pow_mul,pow_mul]

theorem denominator (hM : 2 ≤ M) (hn : finrank ℚ L ≤ n) (B : PowerBasis ℚ L)
    (hi : IsIntegral ℤ B.gen) (hb : ∀ τ : L →ₐ[ℚ] ℂ, ‖τ B.gen‖ ≤ (M:ℝ)^b) :
    ∃ d : ℕ, 0 < d ∧ d ≤ M^discrExp b n ∧
      ∀ z : L, IsIntegral ℤ z → (d:L)*z ∈ Algebra.adjoin ℤ ({B.gen} : Set L) := by
  have hD : IsIntegral ℤ (Algebra.discr ℚ B.basis) :=
    Algebra.discr_isIntegral ℚ (fun i => by rw [B.basis_eq_pow]; exact hi.pow _)
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hD
  have hnz : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact (Algebra.discr_not_zero_of_basis ℚ B.basis) ha.symm
  refine ⟨a.natAbs,Int.natAbs_pos.mpr hnz,?_,fun z hz => ?_⟩
  · have hu := discr_bound hM hn B hb
    rw [← ha,← IsScalarTower.algebraMap_apply ℤ ℚ ℂ,algebraMap_int_eq,Int.coe_castRingHom,
      norm_int] at hu
    exact_mod_cast hu
  · have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := B) hi hz
    rw [← ha,algebraMap_smul,zsmul_eq_mul] at h
    obtain ⟨t,ht⟩ := Int.dvd_natAbs_self (a := a)
    have he : (a.natAbs : L) * z = t • ((a:L)*z) := by
      rw [← Int.cast_natCast,ht,Int.cast_mul,zsmul_eq_mul]
      ring
    rw [he]
    exact Subalgebra.zsmul_mem _ h _

theorem characteristic (L : Type*) [Field L] [Algebra ℚ L] : CharZero L := by
  constructor
  intro a b hab
  apply Nat.cast_injective (R := ℚ)
  apply (algebraMap ℚ L).injective
  rwa [map_natCast,map_natCast]

omit [FiniteDimensional ℚ L] in
/-- The localization of the abstract order embeds into the ambient field.
Its image contains every element whose multiple by the denominator lies
in the generated order. -/
theorem model_embedding (hx : IsIntegral ℤ x) {N : ℕ} (hN : 0 < N) :
    ∃ g : Model (minpoly ℤ x) N →+* L, Function.Injective g ∧
      ∀ z : L, (N:L)*z ∈ Algebra.adjoin ℤ ({x} : Set L) → ∃ w, g w = z := by
  let := characteristic L
  let R := AdjoinRoot (minpoly ℤ x)
  let T := Model (minpoly ℤ x) N
  let S := Algebra.adjoin ℤ ({x} : Set L)
  let e : R ≃ₐ[ℤ] S := minpoly.equivAdjoin hx
  let u : R →+* L := S.val.toRingHom.comp e.toAlgHom.toRingHom
  have hu : Function.Injective u := Subtype.val_injective.comp e.injective
  have hn : IsUnit (u (N:R)) := by
    rw [map_natCast,isUnit_iff_ne_zero]
    exact Nat.cast_ne_zero.mpr hN.ne'
  let g : T →+* L := IsLocalization.Away.lift (N:R) hn
  have hg (r : R) : g (algebraMap R T r) = u r := IsLocalization.Away.lift_eq _ hn r
  refine ⟨g,?_,fun z hz => ?_⟩
  · apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (N:R)) g).mpr
    intro v w
    exact ⟨fun h => congrArg g h,fun h => by
      rw [hg,hg] at h
      rw [hu h]⟩
  · obtain ⟨v,hv⟩ := e.surjective ⟨_,hz⟩
    have hv' : u v = (N:L)*z := congrArg Subtype.val hv
    obtain ⟨w,hw⟩ := (show (N:T) ∣ algebraMap R T v from (model_unit (minpoly ℤ x) N).dvd)
    have hh := congrArg g hw
    rw [hg,hv',map_mul,map_natCast] at hh
    exact ⟨w,(mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN.ne') hh).symm⟩

end BeyondBox.ArithmeticChart
