module

public import BeyondBox.SphereCaps.Principal
public import BoxMoments.Geometry.Fixed

/-!
# Pulling exceptional subsets back along a dominant inverse chart
-/

@[expose] public section

noncomputable section

open Finset Filter MvPolynomial BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.SphereCaps

variable {t n : ℕ} {Q : Form} {j : Fin t} {Y : FixedPair}

theorem Coordinates.image_integral (c : Coordinates t n) (v : Tuple t ℤ) :
    c.image (fun i => (v i : ℂ)) = (content v : ℂ)^c.degree •
      (fun i => (eval (primitive v) (c.p i) : ℂ)) := by
  have he : v = (content v : ℤ) • primitive v := by
    funext i
    exact (Int.ediv_mul_cancel (content_dvd v i)).symm.trans (mul_comm _ _)
  funext i
  have hc : c.image (fun j => (v j : ℂ)) i = (eval v (c.p i) : ℂ) :=
    (MvPolynomial.map_eval (Int.castRingHom ℂ) v (c.p i)).symm
  rw [hc]
  conv_lhs => rw [he,(c.homogeneous i).eval_smul]
  simp [smul_eq_mul]

/-- Standard projective embedding data, including separation of proper
closed subsets and the normalization of a hyperplane height. -/
structure Embedded (Y : FixedPair) (n : ℕ) where
  complexPoints : Set (Fin (n+1) → ℂ)
  image : Y.datum.Point → Fin (n+1) → ℂ
  nonzero : ∀ y, image y ≠ 0
  belongs : ∀ y, image y ∈ complexPoints
  separate : ∀ Z : Set Y.X, IsClosed Z → Z ≠ Set.univ →
    ∃ (d : ℕ) (G : MvPolynomial (Fin (n+1)) ℂ), G.IsHomogeneous d ∧
      (∃ w ∈ complexPoints, eval w G ≠ 0) ∧
      ∀ y : Y.datum.Point, Y.point y ∈ Z → eval (image y) G = 0
  A : ℝ
  ample : ∀ (y : Y.datum.Point) (v : Fin (n+1) → ℤ) (z : ℂ),
    z ≠ 0 → image y = z • (fun i => (v i : ℂ)) →
      Y.datum.ample y ≤ BoxMoments.Metrics.projective v + A

/-- Algebraic chart of the inverse with no variable exceptional locus.
Dominance is tested by homogeneous equations on the target. -/
structure Graph (Q : Form) (j : Fin t) (Y : FixedPair) where
  n : ℕ
  B : Embedded Y n
  coordinates : Coordinates t n
  H : Y.datum.Point → ℝ
  D : Y.datum.Point → ℝ
  base : Multi t
  proper : ProperForm Q base
  dominant : ∀ (G : MvPolynomial (Fin (n+1)) ℂ) (d : ℕ), G.IsHomogeneous d →
    (∃ w ∈ B.complexPoints, eval w G ≠ 0) →
    ∃ v ∈ Q.cone t, eval (coordinates.image v) G ≠ 0
  chart : ∀ v : Tuple t ℤ, EqualPositive Q v →
    BeyondBox.SphereBands.RegularBlocks (Q.grad (F := ℝ)) (fun i k => (v (i,k) : ℝ)) →
    diff j v ≠ 0 → eval (fun i => (v i : ℂ)) base ≠ 0 →
    ∃ (y : Y.datum.Point) (z : ℂ), z ≠ 0 ∧
      B.image y = z • coordinates.image (fun i => (v i : ℂ)) ∧
      H y = h v ∧ D y = h (diff j v)

/-- Intersect the chart, the complement of the diagonal, and the pullback
of a single homogeneous section avoiding a specified proper closed set. -/
theorem Graph.lift (U : Graph Q j Y) (ht : 1 < t) (s : Set Y.datum.Point)
    (hs : s ∈ Y.datum.generic) :
    ∃ P : Multi t, ProperForm Q P ∧ ∀ v : Tuple t ℤ, EqualPositive Q v →
      BeyondBox.SphereBands.RegularBlocks (Q.grad (F := ℝ)) (fun i k => (v (i,k) : ℝ)) →
      eval (fun i => (v i : ℂ)) P ≠ 0 → diff j v ≠ 0 ∧
      ∃ y ∈ s, U.H y = h v ∧ U.D y = h (diff j v) ∧
        Y.datum.ample y ≤ BoxMoments.Metrics.projective
          (fun i => eval (primitive v) (U.coordinates.p i)) + U.B.A := by
  obtain ⟨Z,hZ,hne,hs⟩ := (Y.eventually_iff (fun y => y ∈ s)).mp hs
  obtain ⟨d,G,hg,hn,hzero⟩ := U.B.separate Z hZ hne
  have hp := U.coordinates.proper hg (U.dominant G d hg hn)
  obtain ⟨D,hd,hoff⟩ := off_diagonal Q j ht
  refine ⟨_,(U.proper.mul hd).mul hp,?_⟩
  intro v hv hr he
  rw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff,U.coordinates.eval_pull] at he
  have hd := hoff v he.1.2
  obtain ⟨y,z,hz,hy,hH,hD⟩ := U.chart v hv hr hd he.1.1
  have hmem : y ∈ s := by
    apply hs
    intro h
    have hz' := hzero y h
    rw [hy,hg.eval_smul] at hz'
    exact mul_ne_zero (pow_ne_zero _ hz) he.2 hz'
  refine ⟨hd,y,hmem,hH,hD,?_⟩
  have hn' : v ≠ 0 := by intro h; apply hd; funext i; simp [h,diff]
  have hc : (content v : ℂ) ≠ 0 := by exact_mod_cast (content_pos _ hn').ne'
  rw [U.coordinates.image_integral,← mul_smul] at hy
  exact U.B.ample y _ _ (mul_ne_zero hz (pow_ne_zero _ hc)) hy

end BeyondBox.SphereCaps
