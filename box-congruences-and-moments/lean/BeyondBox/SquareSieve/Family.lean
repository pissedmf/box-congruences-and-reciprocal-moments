module

public import BeyondBox.SquareSieve.Samples
public import BeyondBox.SquareSieve.Tail
public import BeyondBox.SquareSieve.Resolution
public import BeyondBox.SquareTail.Main
public import BeyondBox.CubicFourier.Sieve

/-!
# Combining the uniform counts and the two rational-point arguments
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Filter

/-- Fixed models for the two height comparisons. The fixed congruence
modulus may be enlarged to include all chosen initial conditions. -/
structure Charts (a : ℕ) (κ : ℝ) where
  P : ℕ
  hP : 200 ≤ P
  powers : Resolutions (suitable P a κ) κ
  tail : ∀ r : ℕ, Nonempty (SquareTail.Model (domain samples P a) r)

/-- The analytic data use the same sample set at every height. -/
structure Analysis (hard : Bool) (κ : ℝ) where
  W : Window
  l : ℝ
  c : ℝ
  hc : 0 < c
  family : CubicFourier.Family hard samples (weight W) κ l c

variable {hard : Bool} {a : ℕ} {κ : ℝ}

def Charts.setup (g : Charts a κ) (f : Analysis hard κ) (v : RationalTruncation) :
    Setup a κ where
  S := samples
  w := weight f.W
  P := g.P
  c := f.c
  l := f.l
  hP := g.hP
  hc := f.hc
  hl := f.family.positive
  support := samples_weighted _ _
  estimate := f.family.estimate
  repetitions := repetitions_of_resolutions v (by linarith [f.family.upper]) g.powers
  tail δ hδ _ _ := SquareTail.large_positive v g.tail
    (by linarith [f.family.lower] : 0 < κ) (by linarith [f.family.upper]) hδ
    (by norm_num : (0 : ℝ) < 3 / 8) (by norm_num : (1 : ℝ) ≤ 14400)
    (largeBad_conditions (samples_weighted f.W κ) f.family.lower g.P a δ)

/-- Scope of the two independent analytic and geometric presentations. -/
def Inputs (hard : Bool) (a : ℕ) : Prop :=
  ∀ κ : ℝ, (if hard then 3 / 2 else 5 / 4) < κ →
    κ < (if hard then 25 / 16 else 3 / 2) →
    Nonempty (Charts a κ) ∧ Nonempty (Analysis hard κ)

theorem setups (v : RationalTruncation) (I : Inputs true a) :
    ∀ κ : ℝ, 3 / 2 < κ → κ < 25 / 16 → Nonempty (Setup a κ) := by
  intro κ hk hu
  obtain ⟨⟨g⟩,⟨f⟩⟩ := I κ hk hu
  exact ⟨g.setup f v⟩

theorem choose_period {ε : ℝ} (he : 0 < ε) :
    ∃ κ : ℝ, 5 / 4 < κ ∧ κ < 3 / 2 ∧
      (9 - 2 * κ) * (7 / 12 - ε) < 5 - κ := by
  let d := min (1 / 16 : ℝ) ε
  have hd : 0 < d := lt_min (by norm_num) he
  have hu : d ≤ 1 / 16 := min_le_left _ _
  have hl : d ≤ ε := min_le_right _ _
  refine ⟨3 / 2 - d, by linarith, by linarith, ?_⟩
  nlinarith [mul_pos hd he]

/-- The complete-period variant does not use the improved Fourier saving. -/
theorem period_supply (v : RationalTruncation) (pnt : PNT15)
    (ha : a = 1 ∨ a = 3) (I : Inputs false a) :
    Supply (Realized a) (fun n => n) (7 / 12) := by
  refine change_scale (by norm_num : (3 / 2 : ℝ) < 9 / 2) choose_period fun κ hk hk' => ?_
  obtain ⟨⟨g⟩,⟨f⟩⟩ := I κ hk hk'
  exact (g.setup f v).distinct pnt ha hk (by linarith)

/-- The numerical tests in the synthesis. These equalities give no
analytic estimate beyond the frequency threshold. -/
theorem target_values :
    2 * (8/5 : ℝ) - 3 = 1/5 ∧ (1/8 : ℝ) < 1/5 ∧
    ratio (8/5) = 17/29 ∧ ratio (8/5) / 30 = 17/870 ∧
    (5 - 4 : ℝ) = 1 ∧ (9 - 2 * 4 : ℝ) = 1 := by
  norm_num [ratio]

/-- For any fixed number of slots, the strict repetition inequality
has already failed sufficiently close to two. -/
theorem slots_grow {s κ : ℝ} (hs : 0 < s) (hk : 2 - 10 / s ≤ κ) :
    ¬ 10 < (2 - κ) * s := by
  have h : 2 - κ ≤ 10 / s := by linarith
  exact not_lt.mpr ((le_div_iff₀ hs).mp h)

end BeyondBox.SquareSieve
