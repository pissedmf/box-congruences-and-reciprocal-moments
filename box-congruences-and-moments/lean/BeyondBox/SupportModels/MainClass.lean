module

public import BeyondBox.SupportModels.Combine

/-!
# The log canonical, shared coordinate and congruence classes
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

variable {I κ : Type*} [Fintype I] [Fintype κ] {S : Scale} {V : Fibre S I} {r : ℕ}
  {B : Base V} {G : B.Chart r κ} {O : G.Y.datum.Point → Prop} {pairs : FixedPair → Prop}

namespace Machine

variable {C : Type} [AddCommGroup C] [Module ℝ C]
  {P : Polarization.Models C} {R : Relative.Resolution pairs G}
  {u : Type*} [Fintype u] {f : G.Point → Option u → ℤ}
  (M : Machine R P) (T : Relative.Coordinates R.B) (Z : Relative.Zeros R.B f) (t : ℝ)

def shared := ∑ j, T.Z j

theorem shared_metric : R.B.T.represents (R.B.pull (shared T))
    (fun z => poles (Relative.base z)) := by
  have h (j : Relative.Base B.D κ) : R.B.T.represents (R.B.pull (T.Z j))
      (fun z => pole (Relative.base z j)) := by
    have he (z : G.Point) : z.f.val (G.M.A.q (MvPolynomial.X (.inl j))) =
        ((Relative.base z j:ℤ):ℚ) := z.reads _
    simpa only [he,Birational.coordinate,pole,Relative.Coordinates.Z] using T.projective (.inl j)
  rw [shared,map_sum]
  have hh := R.B.T.sum (fun j => R.B.pull (T.Z j)) (fun j z => pole (Relative.base z j)) h
  convert hh using 1
  funext z
  simp [poles,Finset.sum_apply]

def initial := M.pull R.F.kd + (2:ℝ) • M.pull (shared T)

def principal := M.initial T + (1 + r*t) • M.pull Z.F

theorem initial_metric : Agrees (ordinary G) (M.height (M.initial T))
    (fun z _ => Sections.total (R.F.before z) + 2 * Metrics.total (Relative.base z)) := by
  have h := M.compatible _ _ (shared_metric T)
  simp only [total_poles] at h
  exact (M.tensor _ _).trans ((M.compatible _ _ R.F.first).add
    ((M.linear 2 _).trans (h.mul 2)))

theorem metric : Agrees (ordinary G) (M.height (M.principal T Z t))
    (fun z _ => main R t Z z) := by
  have h := M.compatible _ _ (R.B.realizes Z.nonnegative)
  exact (M.tensor _ _).trans ((M.initial_metric T).add
    ((M.linear (1 + r*t) _).trans (h.mul (1 + r*t))))

variable (A : G.Lifts O) (bound : Site A.Q → Prop) (σ : ℝ)

theorem diagonal (hr : 3 ≤ r) (hp : ∀ z, f z none = B.readPrime z.b)
    (hb : ∀ z, bound z → HasSize (S.N z.i) 2 z.x z.c ∧ (S.N z.i:ℝ)^σ < z.p) :
    Nonempty (Height.Arithmetic (FixedPair.dataOf pairs) κ (Sampling.along A bound)
      (fun w => S.N (Sampling.idx A w)) r B.D.E.P.slope σ t
      (M.heights A (M.principal T Z t))) := by
  apply arithmetic A R bound σ t hr Z hp hb
  have h := ((M.metric T Z t).pull (ordinary_lift A bound)).1
  simp only [Mean.constant] at h
  exact h

end Machine

end BeyondBox.SupportModels
