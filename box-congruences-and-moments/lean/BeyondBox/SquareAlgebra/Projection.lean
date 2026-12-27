module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Noetherian descent for polynomial relations on variable grids
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Filter MvPolynomial

/-- A prime component whose projection satisfies no polynomial relation. -/
def DenseProjection {σ τ : Type*} (i : σ → τ) (I : Ideal (MvPolynomial τ ℚ)) : Prop :=
  ∀ P : MvPolynomial σ ℚ, P ≠ 0 → rename i P ∉ I

variable {σ τ : Type*} (i : σ → τ)
  (A : ℝ → (τ → ℚ) → Prop)

/-- On any prime component with dense projection, admissible points at large
height avoid a fixed dense open. -/
def AvoidsGeneric : Prop :=
  ∀ I : Ideal (MvPolynomial τ ℚ), I.IsPrime → DenseProjection i I →
  ∃ q ∉ I, ∀ᶠ H : ℝ in atTop, ∀ t : τ → ℚ, A H t → I ≤ RingHom.ker (eval t) → eval t q = 0

private theorem cut_strict (I : Ideal (MvPolynomial τ ℚ)) (q : MvPolynomial τ ℚ) (hq : q ∉ I) :
    I < I ⊔ Ideal.span {q} := by
  refine lt_of_le_of_ne le_sup_left fun he => hq ?_
  rw [he]
  exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton q))

private theorem cut_subset {I : Ideal (MvPolynomial τ ℚ)} {q : MvPolynomial τ ℚ} {t : τ → ℚ}
    (ht : I ≤ RingHom.ker (eval t)) (hq : eval t q = 0) :
    I ⊔ Ideal.span {q} ≤ RingHom.ker (eval t) :=
  sup_le ht (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hq)))

variable [Finite τ]

private theorem projected_relation_aux (ha : AvoidsGeneric i A) (I : Ideal (MvPolynomial τ ℚ)) :
    ∃ P : MvPolynomial σ ℚ, P ≠ 0 ∧ ∀ᶠ H : ℝ in atTop,
    ∀ t, A H t → I ≤ RingHom.ker (eval t) → eval (t ∘ i) P = 0 := by
  induction I using IsNoetherian.induction with
  | hgt M ih =>
    change Ideal (MvPolynomial τ ℚ) at M
    by_cases hd : DenseProjection i M
    · have ht : M ≠ ⊤ := fun h => hd 1 one_ne_zero (by rw [h]; exact Submodule.mem_top)
      by_cases hp : M.IsPrime
      · obtain ⟨q, hq, he⟩ := ha M hp hd
        obtain ⟨P, hP, he'⟩ := ih _ (cut_strict M q hq)
        refine ⟨P, hP, ?_⟩
        filter_upwards [he, he'] with H he he' t ha' ht'
        exact he' t ha' (cut_subset ht' (he t ha' ht'))
      · obtain ⟨q, hq, r, hr, hqr⟩ := (Ideal.not_isPrime_iff.mp hp).resolve_left ht
        obtain ⟨P, hP, he⟩ := ih _ (cut_strict M q hq)
        obtain ⟨Q, hQ, he'⟩ := ih _ (cut_strict M r hr)
        refine ⟨P * Q, mul_ne_zero hP hQ, ?_⟩
        filter_upwards [he, he'] with H he he' t ha' ht'
        have h0 : eval t (q * r) = 0 := ht' hqr
        rw [map_mul, mul_eq_zero] at h0 ⊢
        exact h0.imp (fun h => he t ha' (cut_subset ht' h))
          (fun h => he' t ha' (cut_subset ht' h))
    · unfold DenseProjection at hd
      push Not at hd
      obtain ⟨P, hP, hp⟩ := hd
      refine ⟨P, hP, Eventually.of_forall fun _ t _ ht => ?_⟩
      rw [← eval_rename]
      exact ht hp

/-- Componentwise exclusion yields a single relation, uniform in the height.
Nonprime cuts are combined by multiplication. -/
theorem projected_relation (ha : AvoidsGeneric i A) :
    ∃ P : MvPolynomial σ ℚ, P ≠ 0 ∧ ∀ᶠ H : ℝ in atTop,
    ∀ t, A H t → eval (t ∘ i) P = 0 := by
  obtain ⟨P, hP, he⟩ := projected_relation_aux i A ha ⊥
  exact ⟨P, hP, he.mono fun _ h t ht => h t ht bot_le⟩

end BeyondBox.SquareAlgebra
