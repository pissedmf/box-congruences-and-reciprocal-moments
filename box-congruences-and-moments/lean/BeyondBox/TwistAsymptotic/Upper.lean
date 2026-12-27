module

public import BeyondBox.TwistAsymptotic.OnePoint
public import BeyondBox.TwistKummer.Radical
public import Mathlib.Tactic.Choose

/-!
# One-point upper bounds from quartic radical density
-/

@[expose] public section

noncomputable section

open Finset Filter Asymptotics
open scoped Classical

namespace BeyondBox.TwistAsymptotic

open BeyondBox.RadicalBound

/-- Rational directions carrying their positive squarefree label. -/
abbrev Parameter (A B : ℤ) :=
  {p : ℕ × ℚ // 0 < p.1 ∧ Squarefree p.1 ∧ 0 < squarePart (rawQ A B p.2) ∧
    rawQ A B p.2 = (p.1 : ℤ) * (squarePart (rawQ A B p.2) : ℤ) ^ 2}

variable {A B : ℤ} {H : ℕ → ℚ → ℝ} {C α : ℝ}

def parameterHeight (p : Parameter A B) : ℝ := naive p.val.2
def parameterSquare (p : Parameter A B) : ℕ := squarePart (rawQ A B p.val.2)
def parameterValue (p : Parameter A B) : ℕ := p.val.1 * parameterSquare p ^ 2

theorem parameter_pos (p : Parameter A B) : 0 < parameterValue p :=
  mul_pos p.property.1 (pow_pos p.property.2.2.1 _)

theorem parameter_one_le (p : Parameter A B) : 1 ≤ parameterHeight p := by
  have hd : 1 ≤ p.val.2.den := p.val.2.den_pos
  exact le_trans (by exact_mod_cast hd : (1 : ℝ) ≤ p.val.2.den) (le_max_right _ _)

def parameterGrowth (A B : ℤ) :
    Growth (parameterHeight (A := A) (B := B)) parameterValue 4 where
  one_le := parameter_one_le
  pos := parameter_pos
  cost := Real.log (1 + |(A : ℝ)| + |(B : ℝ)|)
  nonneg := Real.log_nonneg (by linarith [abs_nonneg (A : ℝ), abs_nonneg (B : ℝ)])
  upper := by
    intro p
    have hp : 0 < (parameterValue p : ℝ) := by exact_mod_cast parameter_pos p
    have ht : 0 < parameterHeight p := one_pos.trans_le (parameter_one_le p)
    have he : (parameterValue p : ℝ) = (rawQ A B p.val.2 : ℝ) := by
      unfold parameterValue parameterSquare
      exact_mod_cast p.property.2.2.2.symm
    have hb := rawQ_abs (A := A) (B := B) (x := p.val.2) (show naive p.val.2 ≤ parameterHeight p from le_rfl)
    rw [← he, abs_of_pos hp] at hb
    have h := Real.log_le_log hp hb
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
    exact h.trans_eq (add_comm _ _)

theorem select_parameter (g : HeightData A B H C) (hα : 0 < α) (X : ℝ) :
    ∃ V : Finset (Parameter A B), (V.card : ℝ) = N A B H C α X ∧
      ∀ p ∈ V, (p.val.1 : ℝ) ≤ X ∧
        parameterHeight p ≤ max 1 (Real.exp (2 * C)) * X ^ (1 / 4 + 2 * α) := by
  let D := (positiveTwists X).filter fun d => (pointRows A B H C α X d).Nonempty
  have hsel (d : D) : ∃ p : Parameter A B, p.val.1 = d.val ∧ (p.val.1 : ℝ) ≤ X ∧
      parameterHeight p ≤ max 1 (Real.exp (2 * C)) * X ^ (1 / 4 + 2 * α) := by
    obtain ⟨hd, x, hx⟩ := mem_filter.mp d.property
    obtain ⟨hp, hdx, hs⟩ := positiveTwists_mem.mp hd
    obtain ⟨hm, he⟩ := point_squarePart g hd hx
    refine ⟨⟨(d.val, x), hp, hs, hm, he⟩, rfl, hdx, ?_⟩
    have hpos : 0 < (d.val : ℝ) := by exact_mod_cast hp
    refine (qualify_naive g hd ((pointRows_mem g hd).mp hx)).trans ?_
    exact mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow hpos.le hdx (by positivity)) (by positivity) (by positivity)
  choose f hf using hsel
  have hinj : Function.Injective f := by
    intro d e he
    exact Subtype.ext ((hf d).1.symm.trans ((congrArg (fun p : Parameter A B => p.val.1) he).trans (hf e).1))
  refine ⟨D.attach.image f, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_attach, N, twists, sum_boole]
  · intro p hp
    obtain ⟨d, _, rfl⟩ := mem_image.mp hp
    exact (hf d).2

/-- The arbitrary-cutoff upper bound uses the radical density input for the
quartic. No independent-pair or surface-counting hypothesis occurs here. -/
theorem all_cutoffs_upper (g : HeightData A B H C) (hα : 0 < α)
    (hd : Density (parameterHeight (A := A) (B := B)) parameterValue 4 2)
    {ε : ℝ} (hε : 0 < ε) :
    N A B H C α =O[atTop] fun X => X ^ (1 / 2 + ε) := by
  choose V hV using select_parameter g hα
  have he : N A B H C α = fun X => ((V X).card : ℝ) :=
    funext fun X => (hV X).1.symm
  rw [he]
  exact TwistKummer.quartic (parameterGrowth A B) hd
    (k := fun p => p.val.1) (m := parameterSquare) (fun _ => rfl)
    (M := 1 / 4 + 2 * α) (A := max 1 (Real.exp (2 * C)))
    (by positivity) (le_max_left _ _) hε (Eventually.of_forall fun X => (hV X).2)

end BeyondBox.TwistAsymptotic
