module

public import BeyondBox.SquareAlgebra.Coordinates
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

/-!
# Primitive coordinates and explicit weighted projective height estimates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Real

def veronese (x : Triple) : Fin 5 → ℤ :=
  ![x.1^3, x.1^2*x.2.1, x.1*x.2.1^2, x.2.1^3, x.2.2]

theorem primitive_image {x : Triple} (hp : IsCoprime x.1 x.2.1) :
    IsCoprime (veronese x 0) (veronese x 3) :=
  hp.pow (m := 3) (n := 3)

theorem no_common_factor {x : Triple} (hp : IsCoprime x.1 x.2.1)
    (d : ℤ) (h : ∀ i, d ∣ veronese x i) : IsUnit d :=
  (primitive_image hp).isUnit_of_dvd' (h 0) (h 3)

/-- Sup norm of the five primitive integral coordinates. -/
def size (d u v : ℝ) : ℝ :=
  max ((max |d| |u|) ^ 3) |v|

def coordinateSize (x : Triple) : ℝ := size x.1 x.2.1 x.2.2

theorem veronese_le (x : Triple) (i : Fin 5) :
    |(veronese x i : ℝ)| ≤ coordinateSize x := by
  let m := max |(x.1 : ℝ)| |(x.2.1 : ℝ)|
  have hd : |(x.1 : ℝ)| ≤ m := le_max_left _ _
  have hu : |(x.2.1 : ℝ)| ≤ m := le_max_right _ _
  have hm : 0 ≤ m := le_trans (abs_nonneg _) hd
  have h₁ : |(x.1 : ℝ)|^2 * |(x.2.1 : ℝ)| ≤ m^3 := by
    rw [pow_succ m 2]
    gcongr
  have h₂ : |(x.1 : ℝ)| * |(x.2.1 : ℝ)|^2 ≤ m^3 := by
    rw [pow_succ' m 2]
    gcongr
  have hupp : m^3 ≤ coordinateSize x := le_max_left _ _
  fin_cases i
  · simpa [veronese, abs_pow] using (pow_le_pow_left₀ (abs_nonneg _) hd 3).trans hupp
  · simpa [veronese, abs_mul, abs_pow] using h₁.trans hupp
  · simpa [veronese, abs_mul, abs_pow] using h₂.trans hupp
  · simpa [veronese, abs_pow] using (pow_le_pow_left₀ (abs_nonneg _) hu 3).trans hupp
  · exact le_max_right _ _

theorem size_attained (x : Triple) : ∃ i, |(veronese x i : ℝ)| = coordinateSize x := by
  unfold coordinateSize size
  rcases le_total ((max |(x.1 : ℝ)| |(x.2.1 : ℝ)|)^3) |(x.2.2 : ℝ)| with h | h
  · rw [max_eq_right h]
    exact ⟨4, rfl⟩
  rw [max_eq_left h]
  rcases le_total |(x.1 : ℝ)| |(x.2.1 : ℝ)| with e | e
  · exact ⟨3, by simp [veronese, max_eq_right e, abs_pow]⟩
  · exact ⟨0, by simp [veronese, max_eq_left e, abs_pow]⟩

theorem size_bounds {d u v H : ℝ} (hH : 0 < H) (hd : H / 2 ≤ d)
    (hd' : d ≤ 2*H) (hu : |u| ≤ H) (hv : |v| ≤ 3*H^3) :
    (H / 2)^3 ≤ size d u v ∧ size d u v ≤ (2*H)^3 := by
  have hp : 0 < d := by linarith
  unfold size
  rw [abs_of_pos hp]
  constructor
  · exact le_max_of_le_left (pow_le_pow_left₀ (by positivity) (hd.trans (le_max_left _ _)) _)
  · refine max_le (pow_le_pow_left₀ (le_max_of_le_left hp.le) (max_le hd' (by linarith)) _) ?_
    have ht := pow_pos hH 3
    linarith

theorem log_height_bounds {d u v H : ℝ} (hH : 0 < H) (hd : H / 2 ≤ d)
    (hd' : d ≤ 2*H) (hu : |u| ≤ H) (hv : |v| ≤ 3*H^3) :
    log H - log 2 ≤ log (size d u v) / 3 ∧ log (size d u v) / 3 ≤ log H + log 2 := by
  obtain ⟨hl,hr⟩ := size_bounds hH hd hd' hu hv
  have hpos : 0 < (H / 2)^3 := by positivity
  have l := log_le_log hpos hl
  have r := log_le_log (hpos.trans_le hl) hr
  rw [log_pow, log_div hH.ne' (by norm_num)] at l
  rw [log_pow, log_mul (by norm_num) hH.ne'] at r
  push_cast at l r
  constructor <;> linarith

end BeyondBox.SquareAlgebra
