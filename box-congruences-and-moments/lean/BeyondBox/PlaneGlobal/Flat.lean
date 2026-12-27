module

public import BeyondBox.PlaneGlobal.Model
public import BeyondBox.PlaneGlobal.Freedom
public import BoxMoments.Dimension.Family

/-!
# Flat specialization of a polynomial arc of generic points
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BoxMoments.Dimension BeyondBox.FibreFamily
open scoped Classical

namespace BeyondBox.PlaneGlobal

open scoped Polynomial

variable {k K ι : Type} [Field k] [Field K] [Algebra k K] [Fintype ι]

/-- The standard dimension formula over a discrete valuation ring.
Apply it to the affine algebra generated over k[t] by a tuple u of
polynomials over an extension of k. Evaluation at t=0 ensures that
the special fibre is nonempty. -/
def Flat : Prop :=
  ∀ (k K ι : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Fintype ι]
    (u : ι → K[X]), ∃ S : Point k ι,
      (∀ P : MvPolynomial ι k[X],
        eval₂Hom (Polynomial.mapRingHom (algebraMap k K)) u P = 0 → S.solves P) ∧
      (∀ n (f : Fin n → ι), GenericFree k (u ∘ f) → n ≤ S.dim)

structure GenericPoint {k ι : Type} [Field k] [Fintype ι] (V : Set (ι → k)) where
  L : Type
  [field : Field L]
  [coeff : Algebra k L]
  x : ι → L
  relations : ∀ P : MvPolynomial ι k, (∀ z ∈ V, eval z P = 0) → aeval x P = 0
  size : number V 0 ≤ coordinateRank k x

attribute [instance] GenericPoint.field GenericPoint.coeff

omit [Fintype ι] in
theorem scaled_curve (w : ι → ℕ) (x : ι → K) (P : MvPolynomial ι k)
    (hp : aeval x P = 0) :
    eval₂Hom (Polynomial.mapRingHom (algebraMap k K)) (curve w x) (spread w P) = 0 := by
  let φ := Polynomial.C.comp (algebraMap k K)
  rw [spread_eval w P φ _ Polynomial.X (fun _ => Polynomial.map_C ..)
    (Polynomial.map_X _) (Polynomial.C ∘ x) (curve w x) (fun _ => rfl)]
  have he := congrArg (Polynomial.C : K →+* K[X]) hp
  rw [aeval_def,← coe_eval₂Hom,map_eval₂Hom,map_zero] at he
  exact mul_eq_zero_of_right _ he

theorem specialize [IsAlgClosed k] (hf : Flat) {V : Set (ι → k)} (X : GenericPoint V)
    (w : ι → ℕ) :
    ∃ S : Point k ι, number V 0 ≤ S.dim ∧
      ∀ P : MvPolynomial ι k, (∀ z ∈ V, eval z P = 0) → aeval (S.raw w) P = 0 := by
  obtain ⟨S,hS,hf'⟩ := hf k X.L ι (curve w X.x)
  obtain ⟨f,hf,_⟩ := FibreFamily.select k X.x (fun _ => True)
  refine ⟨S,X.size.trans (hf' _ f (free_curve hf (w ∘ f))),fun P hp => ?_⟩
  exact (S.scaled w P).mp (hS _ (scaled_curve w _ P (X.relations P hp)))

end BeyondBox.PlaneGlobal
