module

public import BeyondBox.SquareSieve.Bounds
public import BeyondBox.SquareSieve.Family
public import BeyondBox.SquareSieve.RootAction

/-!
# Conditional lower bounds from the controlled-square construction
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareSieve

variable {v : PrimePlaces} {a : ℕ} {b : ℝ}

theorem lower_icosahedral (hs : Supply (Parameter v a) (fun n => n) b) :
    Lower NA5 (b / 30) := by
  have h : Supply Regular discHeight (b / (↑(30 : ℕ) : ℝ)) := by
    refine hs.power (e := 30) (by decide) ?_
    rintro n ⟨_,_,_,E,_,_,he,_,_,_,hd,_⟩
    refine ⟨E,⟨he.1,he.2.1,he.2.2.2.2⟩,?_⟩
    rw [discHeight,hd,Nat.cast_pow]
  simpa [NA5] using h.lower_field (fun _ he => he.1)

theorem lower_quintic (hs : Supply (Parameter v a) (fun n => n) b) :
    Lower quinticDiscs (b / 2) := by
  have h : Supply GoodQuinticDisc (fun n => n) (b / (↑(2 : ℕ) : ℝ)) := by
    refine hs.power (e := 2) (by decide) ?_
    rintro n ⟨_,_,_,_,L,_,_,hl,_,_,_,hd,_⟩
    exact ⟨n ^ 2,⟨L,hl,hd⟩,by rw [Nat.cast_pow]⟩
  simpa [quinticDiscs] using h.lower_nat

theorem lower_quadratic (hs : Supply (RealizedFields v.data a) (fun n => n) b)
    (ha : a = 1 ∨ a = 3) (hq : QuadraticTheory v.data) (ht : TamePair v.data) :
    Lower (quadraticBases v a) b := by
  have h : Supply (GoodQuadratic v a) discHeight (b / (↑(1 : ℕ) : ℝ)) := by
    refine hs.power (e := 1) (by decide) ?_
    rintro n ⟨hn,hns,hc,ρ,h,_⟩
    obtain ⟨K,hK,hd⟩ := h.quadratic ha hn hc hns hq ht
    refine ⟨fixedOf K,good_quadratic hK,?_⟩
    change (v.data.disc K : ℝ) = _
    rw [hd,pow_one]
  simpa [quadraticBases] using h.lower_field (fun _ he => he.1)

/-- The main statement of D05 in terms of the literal counting function. -/
theorem distinct_parameters (V : RationalTruncation) (pnt : PNT15)
    (ha : a = 1 ∨ a = 3) (I : Inputs true a)
    (spec : HasSpecializations v.data) (tame : TameFormula v.data) :
    Lower (parametersUpTo v a) (55 / 94) := by
  have hs := field_supply pnt ha (setups V I) spec tame
  exact (hs.weaken (fun _ h => parameters h)).lower_nat

/-- D05, all three corollaries. The geometric presentations, analytic models
and local number field inputs are explicit in the statement. -/
theorem bounds (V : RationalTruncation) (pnt : PNT15)
    (ha : a = 1 ∨ a = 3) (I : Inputs true a)
    (hr : RootRamification v) (tame : TameFormula v.data)
    (quad : QuadraticTheory v.data) (cyclic : TamePair v.data) :
    Lower NA5 (11 / 564) ∧ Lower quinticDiscs (55 / 188) ∧
      Lower (quadraticBases v a) (55 / 94) := by
  have hs := field_supply pnt ha (setups V I) hr.specializations tame
  have hp : Supply (Parameter v a) (fun n => n) (55 / 94) :=
    hs.weaken fun _ h => parameters h
  rw [show (11 : ℝ) / 564 = 55 / 94 / 30 by norm_num,
    show (55 : ℝ) / 188 = 55 / 94 / 2 by norm_num]
  exact ⟨lower_icosahedral hp,lower_quintic hp,lower_quadratic hs ha quad cyclic⟩

/-- The limiting lower bound from the simpler period estimate. -/
theorem period_bound (V : RationalTruncation) (pnt : PNT15)
    (ha : a = 1 ∨ a = 3) (I : Inputs false a)
    (hr : RootRamification v) (tame : TameFormula v.data) :
    Lower NA5 (7 / 360) := by
  have hp : Supply (Parameter v a) (fun n => n) (7 / 12) :=
    (period_supply V pnt ha I).weaken fun _ h => parameters (h.fields hr.specializations tame)
  rw [show (7 : ℝ) / 360 = 7 / 12 / 30 by norm_num]
  exact lower_icosahedral hp

end BeyondBox.SquareSieve
