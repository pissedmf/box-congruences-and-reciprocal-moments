module

public import BeyondBox.FibreFamily.Series
public import BeyondBox.Size.Clearing
public import BeyondBox.Jacobian.Smooth

/-!
# Preserving every Gauss filtration under coefficient differentiation
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {A : Subfield K} {z : K}

structure GaussField (D : Scale K) (A : Subfield K) (z : K) where
  expansion : Expansion D A
  high : D.high z 0
  free : Transcendental (ground D A) (D.red (D.inside high))
  fraction : letI := (aeval z : Polynomial A →ₐ[A] K).toRingHom.toAlgebra
             IsFractionRing (Polynomial A) K

namespace GaussField

variable (G : GaussField D A z)

include G in
theorem test (p : Polynomial A) (t : ℝ) :
    D.high (aeval z p) t ↔ ∀ i, D.high (p.coeff i) t := by
  rw [aeval_def,eval₂_eq_eval_map,gauss G.high G.free]
  · simp only [coeff_map]
    rfl
  · intro i
    rw [coeff_map]
    exact (p.coeff i).property

include G in
theorem exact_z : D.Exact z 0 := by
  refine Scale.exact_of_bound G.high ?_
  intro t ht
  have he := (G.test X t).mp (by rwa [aeval_X]) 1
  have hh : D.high 1 t := by simpa using he
  exact le_of_not_gt fun h => D.strict _ h hh

include G in
theorem finite (p : Polynomial A) (hp : p ≠ 0) : ∃ r, D.Exact (aeval z p) r := by
  let E := G.expansion
  let v (i) : ℝ := (E.series (p.coeff i)).order * E.step
  obtain ⟨j,hj,hmin⟩ := exists_min_image p.support v (support_nonempty.mpr hp)
  refine ⟨v j,Scale.exact_of_bound ?_ ?_⟩
  · rw [G.test]
    intro i
    by_cases hi : i ∈ p.support
    · apply D.lower _ (hmin i hi)
      rw [E.high]
      intro k hk
      refine HahnSeries.coeff_eq_zero_of_lt_order ?_
      exact_mod_cast (lt_of_mul_lt_mul_right hk E.positive.le :
        (k:ℝ) < ((E.series (p.coeff i)).order:ℝ))
    rw [notMem_support_iff.mp hi]
    exact D.zero _
  intro t ht
  by_contra! h
  have hh := (E.high _ _).mp ((G.test p t).mp ht j) _ h
  exact mem_support_iff.mp hj (E.series.injective
    ((HahnSeries.coeff_order_eq_zero.mp hh).trans (map_zero _).symm))

open TrivSqZeroExt in
private theorem extend_polynomial {R : Type} [CommRing R] [Algebra R K]
    [Algebra.FormallySmooth R K] (B : Derivation ℤ R R) :
    ∃ C : Derivation ℤ K K, ∀ x, C (algebraMap R K x) = algebraMap R K (B x) := by
  let f := algebraMap R K
  let c : R →+* DualNumber K := {
    toFun x := inl (f x) + inr (f (B x))
    map_one' := by simp
    map_zero' := by simp
    map_add' x y := by simp only [map_add,inl_add,inr_add]; abel
    map_mul' x y := by
      apply TrivSqZeroExt.ext
      · simp
      simp only [DualNumber.snd_mul,fst_add,snd_add,fst_inl,snd_inl,snd_inr,fst_inr,
        Derivation.leibniz,map_add,smul_eq_mul,map_mul,add_zero,zero_add]
      ring }
  have hc (x : R) : fst (c x) = algebraMap R K x := by simp [c,f]
  obtain ⟨C,hC⟩ := extend_motion c hc
  refine ⟨C,fun x => ?_⟩
  rw [hC]
  change snd (inl (f x) + inr (f (B x)) : DualNumber K) = _
  rw [snd_add,snd_inl,snd_inr,zero_add]

include G in
/-- Here the added base root is still free. The fixed scalars are all
$p$-th powers in equal characteristic $p$. -/
theorem extend {S : Set K} {p : ℕ} [CharP K p]
    (hs : ∀ x ∈ S, ∃ y : K, y^p = x)
    (B : Derivation ℤ A A) (hb : ∀ x : A, ∀ t : ℝ, D.high x t → D.high (B x) t) :
    ∃ C, Allowed D A z S C ∧ ∀ x : A, C x = B x := by
  let := (aeval z : Polynomial A →ₐ[A] K).toRingHom.toAlgebra
  have : IsFractionRing (Polynomial A) K := G.fraction
  have : Algebra.FormallySmooth (Polynomial A) K :=
    .of_isLocalization (nonZeroDivisors _)
  obtain ⟨C,hC⟩ := extend_polynomial (K := K) (vary B)
  have hc (f : Polynomial A) : C (aeval z f) = aeval z (vary B f) := hC f
  have ha (x : A) : C x = (B x : K) := by
    have he := hc (Polynomial.C x)
    rw [aeval_C,vary_constant,aeval_C] at he
    exact he
  refine ⟨C,⟨?_,?_,?_,?_⟩,ha⟩
  · have good (f : Polynomial A) {r : ℝ} (hr : D.high (aeval z f) r) :
        D.high (C (aeval z f)) r := by
      rw [hc,G.test]
      exact fun i => hb _ _ ((G.test f _).mp hr i)
    intro x t hx
    obtain ⟨f,g,hg,he⟩ := IsFractionRing.div_surjective (Polynomial A) x
    have hg' : g ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hg
    obtain ⟨r,hr⟩ := G.finite g hg'
    have hm : aeval z g * x = aeval z f := by
      rw [mul_comm]
      exact (div_eq_iff hr.nz).mp he |>.symm
    have ht := D.mul hr.high hx
    rw [hm] at ht
    have h₁ := D.sub (good _ ht)
      (D.lower (D.mul hx (good g hr.high)) (show r+t ≤ t+r by linarith))
    rw [← hm,Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_sub_cancel_right] at h₁
    exact D.lower (hr.cancel h₁) (by linarith)
  · intro x hx
    exact (ha ⟨x,hx⟩).symm ▸ (B ⟨x,hx⟩).property
  · have he := hc X
    rwa [aeval_X,vary_X,map_zero] at he
  intro x hx
  obtain ⟨y,rfl⟩ := hs x hx
  rw [Derivation.leibniz_pow,nsmul_eq_mul,CharP.cast_eq_zero,zero_mul]

end GaussField

end BeyondBox.FibreFamily
