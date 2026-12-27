module

public import BeyondBox.ArithmeticChart.Monic

/-!
# Propagating a bounded presentation up a simple field extension
-/

@[expose] public section

noncomputable section

open Finset Module Polynomial
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {K L : Type*} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
  [Algebra K L] [IsScalarTower ℚ K L] {m M n N b a d : ℕ}
  {y : Fin m → K} {z : L}

/-- All previously constructed coordinates are embedded in the new field. -/
def prepend (z : L) (y : Fin m → K) : Fin (m+1) → L := Fin.cons z (fun i => algebraMap K L (y i))

/-- The growth budget when the new relation has degree at most d
and symbolic coefficients of cost at most a. -/
def towerExp (n b d a : ℕ) := b + rootExp (n*d) ((b+1)*a) d

theorem Sized.insert [FiniteDimensional ℚ K] [FiniteDimensional ℚ L] (h : Sized y M n b N)
    (hM : 2 ≤ M) (hn : finrank ℚ L ≤ n*d)
    (hs : ∀ τ υ : L →ₐ[ℚ] ℂ,
      (∀ j, τ (prepend z y j) = υ (prepend z y j)) → τ = υ)
    {P : K[X]} (hp : 0 < P.natDegree) (hd : P.natDegree ≤ d)
    (hc : ∀ j, Limited M ((b+1)*a) (P.coeff j))
    (hz : (P.map (algebraMap K L)).eval z = 0) :
    ∃ D : ℕ, Sized (prepend z y) M (n*d) (towerExp n b d a) D := by
  have he := natDegree_map_eq_of_injective (algebraMap K L).injective P
  obtain ⟨D,hD,hD',hw⟩ := root_bound hM hn (hp.trans_eq he.symm) (he.le.trans hd)
    (b := (b+1)*a) (fun j => by rw [coeff_map];exact (hc j).map) hz
  refine ⟨N*D,hn,hs,Nat.mul_pos h.pos hD,?_,?_⟩
  · rw [towerExp,pow_add]
    exact Nat.mul_le_mul h.bound hD'
  · intro j
    rw [Nat.cast_mul]
    cases j using Fin.cases with
    | zero =>
      rw [prepend,Fin.cons_zero,mul_assoc]
      exact (Limited.nat h.bound).mul hw
    | succ j =>
      rw [prepend,Fin.cons_succ,mul_right_comm]
      have hj : Limited M b (algebraMap K L ((N:K)*y j)) := (h.entry j).map
      rw [map_mul,map_natCast] at hj
      exact hj.mul (.nat hD')

section Adjoin

variable (E : IntermediateField ℚ (AlgebraicClosure ℚ)) (w : AlgebraicClosure ℚ)

abbrev Adj := IntermediateField.adjoin E ({w} : Set (AlgebraicClosure ℚ))
abbrev generator : Adj E w := IntermediateField.AdjoinSimple.gen E w

theorem agree_on_adjoin (τ υ : Adj E w →ₐ[ℚ] ℂ)
    (h : ∀ v : E, τ (algebraMap E (Adj E w) v) = υ (algebraMap E (Adj E w) v))
    (hw : τ (generator E w) = υ (generator E w)) : τ = υ := by
  apply AlgHom.ext
  rintro ⟨v,hv⟩
  refine IntermediateField.adjoin_induction E (s := ({w} : Set (AlgebraicClosure ℚ)))
    (motive := fun a ha => τ ⟨a,ha⟩ = υ ⟨a,ha⟩) ?_ h ?_ ?_ ?_ hv
  · rintro _ rfl
    exact hw
  · intro a b ha hb h₁ h₂
    change τ ((⟨a,ha⟩ : Adj E w) + ⟨b,hb⟩) = υ ((⟨a,ha⟩ : Adj E w) + ⟨b,hb⟩)
    rw [map_add,map_add,h₁,h₂]
  · intro a ha h₁
    change τ ((⟨a,ha⟩ : Adj E w)⁻¹) = υ ((⟨a,ha⟩ : Adj E w)⁻¹)
    rw [map_inv₀,map_inv₀,h₁]
  · intro a b ha hb h₁ h₂
    change τ ((⟨a,ha⟩ : Adj E w) * ⟨b,hb⟩) = υ ((⟨a,ha⟩ : Adj E w) * ⟨b,hb⟩)
    rw [map_mul,map_mul,h₁,h₂]

theorem separate_adjoin [FiniteDimensional ℚ E] {v : Fin m → E} (h : Sized v M n b N)
    (τ υ : Adj E w →ₐ[ℚ] ℂ)
    (he : ∀ j, τ (prepend (generator E w) v j) = υ (prepend (generator E w) v j)) :
    τ = υ := by
  apply agree_on_adjoin E w τ υ _ (he 0)
  let e := IsScalarTower.toAlgHom ℚ E (Adj E w)
  have h' : τ.comp e = υ.comp e := by
    apply h.separates
    intro j
    have h₁ := he j.succ
    rw [prepend,Fin.cons_succ] at h₁
    exact h₁
  exact fun c => DFunLike.congr_fun h' c

theorem adjoin_eval {P : E[X]} (hz : aeval w P = 0) :
    (P.map (algebraMap E (Adj E w))).eval (generator E w) = 0 := by
  apply (algebraMap (Adj E w) (AlgebraicClosure ℚ)).injective
  rw [map_zero,← eval₂_eq_eval_map,hom_eval₂,← IsScalarTower.algebraMap_eq]
  exact hz

end Adjoin

end BeyondBox.ArithmeticChart
