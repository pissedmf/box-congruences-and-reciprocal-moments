module

public import BeyondBox.Smooth.Chain
public import BeyondBox.Smooth.Splitting

/-!
# The two rank hypotheses along an affine path
-/

@[expose] public section

noncomputable section

open Finset Matrix Polynomial
open scoped Classical

namespace BeyondBox.Smooth

variable {σ η F : Type*} [Fintype σ] [Fintype η] [DecidableEq σ] [DecidableEq η]
  [Field F] {G : σ → MvPolynomial (σ ⊕ η) F} {d : σ → ℕ}
  {f : (σ ⊕ η) → F[X]} {a : ℕ}

open MvPolynomial in
def jac (G : σ → MvPolynomial (σ ⊕ η) F) (x : (σ ⊕ η) → F) :=
  Matrix.of (fun i j => MvPolynomial.eval x (pderiv j (G i)))

def along (G : σ → MvPolynomial (σ ⊕ η) F) (f : (σ ⊕ η) → F[X]) :=
  Matrix.of (fun i j => MvPolynomial.aeval f (MvPolynomial.pderiv j (G i)))

def initial (G : σ → MvPolynomial (σ ⊕ η) F) (d : σ → ℕ) :=
  fun i => MvPolynomial.homogeneousComponent (d i) (G i)

/-- Full ranks in the affine chart and on its hyperplane at infinity. -/
structure SmoothData (G : σ → MvPolynomial (σ ⊕ η) F) (d : σ → ℕ) : Prop where
  positive : ∀ i, 0 < d i
  degree : ∀ i, (G i).totalDegree ≤ d i
  weight : Fintype.card σ + Fintype.card η ≤ ∑ i, d i
  affine : ∀ x, (∀ i, MvPolynomial.eval x (G i) = 0) → Regular (jac G x)
  infinity : ∀ x, x ≠ 0 → (∀ i, MvPolynomial.eval x (initial G d i) = 0) →
    Regular (jac (initial G d) x)

def On (G : σ → MvPolynomial (σ ⊕ η) F) (f : (σ ⊕ η) → F[X]) : Prop :=
  ∀ i, MvPolynomial.aeval f (G i) = 0

theorem affine [IsAlgClosed F] (hG : SmoothData G d) (he : On G f) :
    ∃ U : Matrix (σ ⊕ η) σ F[X], along G f * U = 1 := by
  refine split_of_regular fun t => ?_
  have h : (along G f).map (eval t) = jac G (fun i => (f i).eval t) := by
    ext i j
    exact evaluate _ _ _
  rw [h]
  exact hG.affine _ fun i => by rw [← evaluate,he,eval_zero]

theorem infinity (hG : SmoothData G d) (he : On G f) (ha : 0 < a)
    (hb : ∀ i, (f i).natDegree ≤ a) (hn : ∃ i, (f i).natDegree = a) :
    Regular (Matrix.of fun i j => (along G f i j).coeff ((d i-1) * a)) := by
  let x := fun i => (f i).coeff a
  have hu : x ≠ 0 := by
    obtain ⟨i,hi⟩ := hn
    have ht : f i ≠ 0 := ne_zero_of_natDegree_gt (show 0 < (f i).natDegree by omega)
    intro hx
    apply leadingCoeff_ne_zero.mpr ht
    rw [leadingCoeff,hi]
    exact congrFun hx i
  have hx (i) : MvPolynomial.eval x (initial G d i) = 0 := by
    unfold x initial
    rw [← direction ha hb (hG.degree i),he,coeff_zero]
  have hm : (Matrix.of fun i j => (along G f i j).coeff ((d i-1)*a)) =
      jac (initial G d) x := by
    ext i j
    simp only [along,of_apply,jac,initial,x,direction ha hb (diff_le (hG.degree i) j),
      diff_part j (hG.positive i)]
  rw [hm]
  exact hG.infinity _ hu hx

omit [DecidableEq σ] [DecidableEq η] in
theorem motion (he : On G f) :
    along G f *ᵥ (fun i => derivative (f i)) = 0 := by
  funext i
  change (∑ j, MvPolynomial.aeval f (MvPolynomial.pderiv j (G i)) *
    derivative (f j)) = 0
  rw [← derivative_subst,he,map_zero]

end BeyondBox.Smooth
