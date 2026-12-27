module

public import BeyondBox.MovingSupports.Bridge
public import BeyondBox.MovingSupports.Isotropy
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Independent coordinates on the generic point of each support
-/

@[expose] public section

noncomputable section

open Finset Filter MvPolynomial
open scoped Classical

namespace BeyondBox.MovingSupports

variable {P Y : Type} {N n : ℕ} {S : SupportSystem P Y}
    {y : ℕ → Y} {X : ℕ → ℝ} {a b : ℝ} {A : ℕ → Finset P}
    {coords : P → Fin N → ℚ}
    {transverse : ℕ → (p : ℕ) → Coeff N p → P → Prop}

def boxPoly {J : Type} (j k : J) (c : Index n → ℚ) : MvPolynomial J ℚ :=
  ∑ i, C (c i) * (MvPolynomial.X j ^ xDeg i * MvPolynomial.X k ^ yDeg i)

private theorem boxPoly_degree {J : Type} (j k : J) (c : Index n → ℚ) :
    (boxPoly j k c).totalDegree ≤ 3*n := by
  refine totalDegree_finsetSum_le ?_
  intro i _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X_pow,totalDegree_X_pow]
  exact (Nat.le_add_left _ _).trans_eq (total_degree i)

private def expRow (i : Index n) : Bool →₀ ℕ :=
  Finsupp.single false (xDeg i) + Finsupp.single true (yDeg i)

private theorem expRow_injective : Function.Injective (expRow (n := n)) := by
  intro i j h
  apply exponents_injective
  have h₁ := DFunLike.congr_fun h false
  have h₂ := DFunLike.congr_fun h true
  simp [expRow] at h₁ h₂
  exact Prod.ext h₁ h₂

theorem box_nonzero {K : Type} [CommRing K] [Algebra ℚ K] (u : Fin N → K)
    (j k : Fin N) (hu : AlgebraicIndependent ℚ (fun b : Bool ↦ if b then u k else u j))
    (c : Index n → ℚ) (hc : c ≠ 0) :
    aeval u (boxPoly j k c) ≠ 0 := by
  intro he
  have he' : boxPoly false true c = 0 :=
    hu.eq_zero_of_aeval_eq_zero _ (by simpa [boxPoly] using he)
  apply hc
  ext i
  have hcoeff := congrArg (fun q : MvPolynomial Bool ℚ ↦ q.coeff (expRow i)) he'
  have hterm (t : Index n) :
      C (c t) * (MvPolynomial.X false ^ xDeg t * MvPolynomial.X true ^ yDeg t) =
      monomial (expRow t) (c t) := by
    simp only [X_pow_eq_monomial,monomial_mul_monomial,C_mul_monomial,mul_one,expRow]
  simp only [boxPoly,hterm,coeff_sum,coeff_monomial,expRow_injective.eq_iff,
    sum_ite_eq,mem_univ,ite_true] at hcoeff
  exact hcoeff

/-- On a support of dimension at least two, the coordinate functions
contain an independent pair as soon as the function field is algebraic
over the algebra that they generate. -/
theorem independent_pair {K : Type} [Field K] [Algebra ℚ K] (u : Fin N → K)
    (hr : 2 ≤ Algebra.trdeg ℚ K)
    (hg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range u)) K) :
    ∃ j k, AlgebraicIndependent ℚ (fun b : Bool ↦ if b then u k else u j) := by
  obtain ⟨t,ht,hb⟩ := isAlgebraic_iff_exists_isTranscendenceBasis_subset.mp hg
  obtain ⟨x,z,hxz⟩ := Cardinal.two_le_iff.mp (hr.trans_eq hb.cardinalMk_eq_trdeg.symm)
  obtain ⟨j,hj⟩ := ht x.property
  obtain ⟨k,hk⟩ := ht z.property
  let f (b : Bool) : t := if b then z else x
  have hf : Function.Injective f := by
    intro b c e
    cases b <;> cases c <;> simp [f,hxz,hxz.symm] at e ⊢
  refine ⟨j,k,?_⟩
  have he : (fun b : Bool ↦ if b then u k else u j) = ((↑) : t → K) ∘ f := by
    funext b
    cases b <;> simp [f,hj,hk]
  rw [he]
  exact hb.1.comp f hf

namespace MovingChart

variable (G : MovingChart X a b A (S.points ∘ y) (Degree coords) transverse)

/-- Evaluate the coordinates at the generic point of each support, in
its own function field. Nonzero degree-bounded functions cut out sets
with bounded lower-dimensional covers by the geometric input. -/
def GenericCoordinates (S : SupportSystem P Y) (y : ℕ → Y)
    (G : MovingChart X a b A (S.points ∘ y) (Degree coords) transverse) : Prop :=
  (∀ᶠ i in atTop, ∃ B : Chart (G.red i) (A i) (window (X i) a b) (X i) G.C,
      B.coord = coords) ∧
  ∃ (K : ℕ → Type) (_hK : ∀ i, Field (K i)) (_hA : ∀ i, Algebra ℚ (K i))
    (u : ∀ i, Fin N → K i),
    (∀ᶠ i in atTop, 2 ≤ Algebra.trdeg ℚ (K i) ∧
      Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (u i))) (K i)) ∧
    ∀ D : ℕ, ∃ B, ∀ᶠ i in atTop, ∀ q : MvPolynomial (Fin N) ℚ, q.totalDegree ≤ D →
      aeval (u i) q ≠ 0 → S.Cover (y i) B {x | aeval (coords x) q = 0}

theorem generic_pairs (h : GenericCoordinates S y G) : AlgebraicPairs S y G := by
  obtain ⟨h,K,hK,hK',u,hu,hcut⟩ := h
  intro n _
  obtain ⟨B,hB⟩ := hcut (3*n)
  refine ⟨B,?_⟩
  filter_upwards [h,hu,hB] with i hi hi' hv
  obtain ⟨j,k,hind⟩ := independent_pair (u i) hi'.1 hi'.2
  obtain ⟨C,hC⟩ := hi
  refine ⟨C,j,k,hC,fun c hc ↦ ?_⟩
  simpa [boxPoly,mon] using hv _ (boxPoly_degree j k c) (box_nonzero (u i) j k hind c hc)

/-- Both geometric cases supply the finite cut, rank and residue
conditions of the transverse selection theorem. -/
theorem alternatives (he : S.GeometricEscape A y) (hd : S.Decomposition)
    {B : ℕ} (hy : ∀ i, S.degree (y i) ≤ B)
    (hcut : ∀ D, ∃ K, ∀ f, Degree coords D f → S.cut K {x | f x = 0})
    (h : ProjectedCurve S y G ∨ GenericCoordinates S y G) : G.Curve ∨ G.Higher :=
  h.imp (G.curve hd hy hcut) fun hg ↦
    G.higher_of_cuts (G.restrictions he) (G.pairs (G.generic_pairs hg)) he

theorem geometric_select (g : Growth X a b A) (hb : UniformBarthe)
    (he : S.GeometricEscape A y) (hd : S.Decomposition)
    {B : ℕ} (hy : ∀ i, S.degree (y i) ≤ B)
    (hcut : ∀ D, ∃ K, ∀ f, Degree coords D f → S.cut K {x | f x = 0})
    (h : ProjectedCurve S y G ∨ GenericCoordinates S y G) :
    TransverseSelection N X a b A (S.points ∘ y) (Degree coords) transverse :=
  MovingChart.select (G.alternatives he hd hy hcut h) g hb.specialize
    ((he.escapes hd hy).polynomial hcut)

end MovingChart
end BeyondBox.MovingSupports
