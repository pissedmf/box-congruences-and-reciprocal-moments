module

public import BeyondBox.TwistRank.Models

/-!
# Two explicit covers with two independent maps of degree two
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.TwistRank

def congruentCurve : Cubic := ⟨0,-1,0⟩

def sextic : ℚ[X] := 6*(X^2-8)*(X^2-2)*(X^2+4)

theorem sextic_simple : sextic.Separable := by
  apply bezout_nat _ _ (-30*X^4 + 24*X^2 + 432) (5*X^5 - 14*X^3 - 184*X) 165888
    (by decide)
  norm_num [sextic,derivative_mul,derivative_pow,C_ofNat]
  ring

def firstCongruent : SectionMap congruentCurve sextic where
  A := X^2 - 2
  B := 6
  L := 12*X
  degree := 2
  nonlinear := le_rfl
  coprime := bezout_nat _ _ 0 1 6 (by decide) (by norm_num)
  degree_eq := by
    rw [show (X^2 - 2 : ℚ[X]).natDegree = 2 by compute_degree!]
    exact max_eq_left (by compute_degree!)
  equation := by
    norm_num [sectionEquation,Cubic.form,congruentCurve,sextic,derivative_mul,derivative_pow,C_ofNat]
    ring

def secondCongruent : SectionMap congruentCurve sextic where
  A := 16 - 2*X^2
  B := 6*X^2
  L := -24
  degree := 2
  nonlinear := le_rfl
  coprime := bezout_nat _ _ 3 1 48 (by decide) (by norm_num; ring)
  degree_eq := by
    rw [show (6*X^2 : ℚ[X]).natDegree = 2 by compute_degree!]
    exact max_eq_right (by compute_degree!)
  equation := by
    norm_num [sectionEquation,Cubic.form,congruentCurve,sextic,derivative_mul,derivative_pow,C_ofNat]
    ring

def congruentModel (pos : Bool) : Model congruentCurve 2 pos where
  shape := ⟨2,2,le_rfl,le_rfl⟩
  F := sextic
  degree := by change sextic.natDegree = 6; unfold sextic; compute_degree!
  simple := sextic_simple
  sign := fun _ => ⟨0,by norm_num [sextic]⟩
  maps := ![firstCongruent, secondCongruent]
  upper := by intro i; fin_cases i <;> exact le_rfl
  attained := ⟨0,rfl⟩
  independent := by
    intro a ha i
    have h₀ := congrArg (Polynomial.eval (0 : ℚ)) ha
    have h₁ := congrArg (Polynomial.eval (1 : ℚ)) ha
    norm_num [Fin.sum_univ_two, firstCongruent, secondCongruent] at h₀ h₁
    fin_cases i
    · change a 0 = 0; linarith
    · change a 1 = 0; linarith

def secondCurve : Cubic := ⟨0,-1,1⟩

def octic : ℚ[X] := (X^2+X+1)*(X^6+5*X^5+11*X^4+7*X^3+X^2+X+1)

theorem octic_simple : octic.Separable := by
  apply bezout_nat _ _
    (13280*X^6 + 55160*X^5 + 106256*X^4 + 64788*X^3 + 38434*X^2 - 3278*X + 8635)
    (-1660*X^7 - 8140*X^6 - 18972*X^5 - 15935*X^4 - 10980*X^3 - 1050*X^2 - 2427*X - 1523)
    5589 (by decide)
  norm_num [octic,derivative_mul,derivative_pow,C_ofNat]
  ring

def firstXarles : SectionMap secondCurve octic where
  A := 1-X^2
  B := X^2+X+1
  L := -X^2-4*X-1
  degree := 2
  nonlinear := le_rfl
  coprime := bezout_nat _ _ (1-X) (2-X) 3 (by decide) (by norm_num; ring)
  degree_eq := by
    rw [show (X^2+X+1 : ℚ[X]).natDegree = 2 by compute_degree!]
    exact max_eq_right (by compute_degree!)
  equation := by
    norm_num [sectionEquation,Cubic.form,secondCurve,octic,derivative_mul,derivative_pow,C_ofNat]
    ring

def secondXarles : SectionMap secondCurve octic where
  A := -2*X-1
  B := X^2+X+1
  L := 2*X^2+2*X-1
  degree := 2
  nonlinear := le_rfl
  coprime := bezout_nat _ _ (2*X+1) 4 3 (by decide) (by norm_num; ring)
  degree_eq := by
    rw [show (X^2+X+1 : ℚ[X]).natDegree = 2 by compute_degree!]
    exact max_eq_right (by compute_degree!)
  equation := by
    norm_num [sectionEquation,Cubic.form,secondCurve,octic,derivative_mul,derivative_pow,C_ofNat]
    ring

def xarlesModel (pos : Bool) : Model secondCurve 2 pos where
  shape := ⟨3,2,by decide,le_rfl⟩
  F := octic
  degree := by change octic.natDegree = 8; unfold octic; compute_degree!
  simple := octic_simple
  sign := fun _ => ⟨0,by norm_num [octic]⟩
  maps := ![firstXarles, secondXarles]
  upper := by intro i; fin_cases i <;> exact le_rfl
  attained := ⟨0,rfl⟩
  independent := by
    intro a ha i
    have h₀ := congrArg (Polynomial.eval (0 : ℚ)) ha
    have h₁ := congrArg (Polynomial.eval (1 : ℚ)) ha
    norm_num [Fin.sum_univ_two, firstXarles, secondXarles] at h₀ h₁
    fin_cases i
    · change a 0 = 0; linarith
    · change a 1 = 0; linarith

end BeyondBox.TwistRank
