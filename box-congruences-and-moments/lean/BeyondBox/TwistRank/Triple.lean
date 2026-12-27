module

public import BeyondBox.TwistRank.Models

/-!
# The signed genus-three example and its positive counterpart
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.TwistRank

def longCurve : Cubic := ⟨-112,-960,0⟩

def longForm : ℚ[X] := -480*X^8 - 658*X^6 - 322*X^4 - 70*X^2 - 6

theorem long_factors : longForm =
    -2*(3*X^2+1)*(5*X^2+3)*(4*X^2-X+1)*(4*X^2+X+1) := by
  unfold longForm
  ring

theorem long_negative (t : ℝ) :
    -480*t^8 - 658*t^6 - 322*t^4 - 70*t^2 - 6 < 0 := by
  linarith [show 0 ≤ t^8 by positivity, show 0 ≤ t^6 by positivity,
    show 0 ≤ t^4 by positivity, sq_nonneg t]

theorem long_simple : longForm.Separable := by
  apply bezout_nat _ _
    (-993041280*X^6 - 635282886*X^4 - 70503930*X^2 - 327680)
    (124130160*X^7 + 121950801*X^5 + 33926018*X^3 + 3185437*X)
    1966080 (by decide)
  norm_num [longForm,derivative_mul,derivative_pow,C_ofNat]
  ring

def longFirst : SectionMap longCurve longForm where
  A := 40*X^2*(3*X^2+1)
  B := (X^2+1)^2
  L := 5*X^2+1
  degree := 4
  nonlinear := by decide
  coprime := bezout_nat _ _ (5*X^2+7) (160-600*X^2) 160 (by decide) (by norm_num; ring)
  degree_eq := by
    rw [show ((X^2+1)^2 : ℚ[X]).natDegree = 4 by compute_degree!]
    exact max_eq_right (by compute_degree!)
  equation := by
    norm_num [sectionEquation,Cubic.form,longCurve,longForm,derivative_mul,derivative_pow,C_ofNat]
    ring

set_option maxHeartbeats 600000 in
def longSecond : SectionMap longCurve longForm where
  A := -6*(10*X^4+5*X^2+1)^2
  B := X^2*(3*X^2+1)*(5*X^2+1)^2
  L := 2*(X^2+1)
  degree := 8
  nonlinear := by decide
  coprime := bezout_nat _ _
    (-62625*X^6-26650*X^4-1145*X^2-64)
    (-501000*X^6-346800*X^4-106650*X^2-10710) 384 (by decide) (by norm_num; ring)
  degree_eq := by
    rw [show (X^2*(3*X^2+1)*(5*X^2+1)^2 : ℚ[X]).natDegree = 8 by compute_degree!]
    exact max_eq_right (by compute_degree!)
  equation := by
    norm_num [sectionEquation,Cubic.form,longCurve,longForm,derivative_mul,derivative_pow,C_ofNat]
    ring

def longThird : SectionMap longCurve longForm where
  A := -32*(4*X^2-X+1)*(4*X^2+X+1)
  B := (3*X^2+1)*(5*X^2+3)
  L := 2*X
  degree := 4
  nonlinear := by decide
  coprime := bezout_nat _ _ (-1785*X^2-1171) (-60928*X^2-9760)
    8192 (by decide) (by norm_num; ring)
  degree_eq := by
    rw [show ((3*X^2+1)*(5*X^2+3) : ℚ[X]).natDegree = 4 by compute_degree!]
    exact max_eq_right (by compute_degree!)
  equation := by
    norm_num [sectionEquation,Cubic.form,longCurve,longForm,derivative_mul,derivative_pow,C_ofNat]
    ring

def longModel : Model longCurve 3 false where
  shape := ⟨3,8,le_rfl,by decide⟩
  F := longForm
  degree := by change longForm.natDegree = 8; unfold longForm; compute_degree!
  simple := long_simple
  sign := by intro h; contradiction
  maps := ![longFirst, longSecond, longThird]
  upper := by intro i; fin_cases i <;> decide
  attained := ⟨1,rfl⟩
  independent := by
    intro a ha i
    have h₀ := congrArg (Polynomial.eval (0 : ℚ)) ha
    have h₁ := congrArg (Polynomial.eval (1 : ℚ)) ha
    have hn := congrArg (Polynomial.eval (-1 : ℚ)) ha
    norm_num [Fin.sum_univ_three, longFirst, longSecond, longThird] at h₀ h₁ hn
    fin_cases i
    · change a 0 = 0; linarith
    · change a 1 = 0; linarith
    · change a 2 = 0; linarith

def longPositiveModel : Model longCurve.inverse 3 true where
  shape := longModel.shape
  F := -longModel.F
  degree := by simpa using longModel.degree
  simple := by
    have hs := longModel.simple
    unfold Polynomial.Separable at *
    rw [map_neg]
    exact hs.neg_left.neg_right
  sign := fun _ => ⟨0,by norm_num [longModel,longForm]⟩
  maps := fun i => (longModel.maps i).inverse
  upper := longModel.upper
  attained := longModel.attained
  independent := longModel.independent

end BeyondBox.TwistRank
