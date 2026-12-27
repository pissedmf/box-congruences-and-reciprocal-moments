module

public import BeyondBox.SparseApplications.Resolve

/-!
# Dense polynomial paths lift through the same primitive parameter
-/

@[expose] public section

noncomputable section

open Polynomial BoxMoments.Curves
open scoped Classical

namespace BeyondBox.SparseApplications

namespace Geometric

variable {ι K : Type*} [Field K] [IsAlgClosed K] {V : Set (ι → K)}
  {f g : ι → K[X]}

/-- The dimension-one property needed below. A proper hypersurface
section of an irreducible affine curve is finite. -/
def Curve (V : Set (ι → K)) : Prop :=
  ∀ Q : MvPolynomial ι K, (∃ x ∈ V, MvPolynomial.eval x Q ≠ 0) →
    {x ∈ V | MvPolynomial.eval x Q = 0}.Finite

def Path (V : Set (ι → K)) (f : ι → K[X]) : Prop :=
  Nonconstant f ∧ ∀ t, atPoint f t ∈ V

theorem dense (hV : Curve V) (hf : Path V f) (Q : MvPolynomial ι K) :
    MvPolynomial.aeval f Q = 0 ↔ ∀ x ∈ V, MvPolynomial.eval x Q = 0 := by
  constructor
  · intro h x hx
    by_contra hn
    obtain ⟨i,hi⟩ := hf.1
    have hfin := (hV Q ⟨x,hx,hn⟩).image fun z => z i
    apply (Set.infinite_univ (α := K)).not_finite
    refine hfin.subset fun u _ => ?_
    obtain ⟨t,ht⟩ := IsAlgClosed.eval_surjective hi.ne' u
    exact ⟨atPoint f t,⟨hf.2 _,by rw [← evaluate,h,eval_zero]⟩,ht⟩
  intro h
  apply Polynomial.funext
  intro t
  rw [evaluate,h _ (hf.2 _),eval_zero]

theorem Resolution.path (R : Resolution f) (hf : Path V f) : Path V R.P := by
  refine ⟨R.nonconstant hf.1,fun t => ?_⟩
  obtain ⟨z,rfl⟩ := IsAlgClosed.eval_surjective R.moves.ne' t
  rw [R.point]
  exact hf.2 _

/-- A rational inverse can have a denominator on the affine curve.
On a moving path, after cancellation, it has no finite pole. -/
theorem Resolution.lift (R : Resolution f) (hV : Curve V)
    (hf : Path V f) (hg : Path V g) :
    ∃ u : K[X], ∀ j, (R.P j).comp u = g j := by
  have hs (Q : MvPolynomial ι K) : MvPolynomial.aeval f Q = 0 ↔
      MvPolynomial.aeval g Q = 0 :=
    (dense hV hf Q).trans (dense hV hg Q).symm
  let i := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let φ := i.comp (MvPolynomial.aeval g)
  have hb : φ R.B ≠ 0 := by
    intro h
    apply R.regular
    apply (hs _).mpr
    apply RatFunc.algebraMap_injective K
    rw [_root_.map_zero]
    exact h
  let z := φ R.A / φ R.B
  have hq (j) : aeval z (R.P j) = inc K (g j) := by
    let Q := clear (R.P j) R.A R.B -
      MvPolynomial.X j * R.B ^ (R.P j).natDegree
    have hm : MvPolynomial.aeval f Q = 0 := by
      unfold Q
      rw [_root_.map_sub,map_clear _ _ R.inverse,← comp_eq_aeval,R.comp,
        _root_.map_mul,MvPolynomial.aeval_X,_root_.map_pow,sub_self]
    have ht : φ Q = 0 := by
      rw [show φ Q = i (MvPolynomial.aeval g Q) from rfl,(hs _).mp hm,_root_.map_zero]
    have hz : φ R.A = z * φ R.B := (div_mul_cancel₀ _ hb).symm
    have he : φ (MvPolynomial.X j) = inc K (g j) := by
      rw [show φ (MvPolynomial.X j) = i (MvPolynomial.aeval g (MvPolynomial.X j))
        from rfl,MvPolynomial.aeval_X]
      rfl
    unfold Q at ht
    rw [_root_.map_sub,map_clear _ _ hz,_root_.map_mul,_root_.map_pow,he,sub_eq_zero] at ht
    exact mul_right_cancel₀ (pow_ne_zero _ hb) ht
  obtain ⟨j,hj⟩ := R.nonconstant hf.1
  obtain ⟨u,hu⟩ := poly_of_aeval hj (hq j)
  refine ⟨u,fun l => RatFunc.algebraMap_injective K ?_⟩
  change i ((R.P l).comp u) = inc K (g l)
  rw [comp_eq_aeval,← aeval_algHom_apply,show i u = z from hu]
  exact hq l

/-- An affine form of the one-place alternative. The coordinates
factor through a single line with a rational inverse, and this one
line lifts every nonconstant polynomial path. -/
def OnePlace (V : Set (ι → K)) (P : ι → K[X]) : Prop :=
  Path V P ∧ (∃ A B : MvPolynomial ι K, MvPolynomial.aeval P B ≠ 0 ∧
    ∀ t, MvPolynomial.eval (atPoint P t) A = t * MvPolynomial.eval (atPoint P t) B) ∧
    ∀ g, Path V g → ∃ u : K[X], ∀ j, (P j).comp u = g j

theorem classification (hV : Curve V) :
    (∃ f, Path V f) ↔ ∃ P, OnePlace V P := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨R⟩ := resolve hf.1
    refine ⟨R.P,R.path hf,⟨R.A,R.B,?_,R.identity⟩,fun _ hg => R.lift hV hf hg⟩
    rw [ne_eq,dense hV (R.path hf),← dense hV hf]
    exact R.regular
  rintro ⟨P,hP⟩
  exact ⟨P,hP.1⟩

end Geometric

end BeyondBox.SparseApplications
