module

public import BeyondBox.SquareSieve.Samples
public import BeyondBox.CubicFourier.BoxFamily

/-!
# Matching the supported arithmetic sample with the prescribed square
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAssembly

open Filter Icosahedron SquareSieve CubicFourier

variable {W : Weight} {κ H : ℝ}

/-- Only the nonzero summands need to satisfy the open box conditions.
The unit test is exactly coprimality in the physical Fourier model. -/
theorem matches_of_support (hH : 0 < H)
    (hw : ∀ x, W H x ≠ 0 → Inside radius H x) (Q : ℕ) :
    Matches samples W H Q := by
  intro x hx
  rw [samples_iff hH,required_iff]
  constructor
  · rintro ⟨_,hq,h⟩
    refine ⟨Nat.coprime_of_dvd ?_,hq⟩
    intro p hp hpQ hpd
    exact h p hp hpQ (Int.natCast_dvd.mpr hpd)
  · rintro ⟨h,hq⟩
    refine ⟨hw x hx,hq,?_⟩
    intro p hp hpQ hpd
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpQ,Int.natCast_dvd.mp hpd⟩) h

theorem supported_matches (hw : ∀ H : ℝ, 0 < H → ∀ x, W H x ≠ 0 → Inside radius H x) :
    ∀ᶠ H : ℝ in atTop, ∀ Q, Qrange H κ Q → Matches samples W H Q := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
  exact fun Q _ => matches_of_support hH (hw H hH) Q

/-- A common modulus exponent for the prescribed square and the ensuing
sieve, in the strict range of the two differencing steps. -/
theorem square_margin (hκ : κ < 25 / 16) :
    ∃ l : ℝ, 0 < l ∧ l < 1 / 100 ∧ 5 * l < 25 / 8 - 2 * κ := by
  obtain ⟨l,hl,hu⟩ := exists_between (lt_min (by norm_num : (0 : ℝ) < 1 / 100)
    (by linarith : 0 < (25 / 8 - 2 * κ) / 5))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu
  exact ⟨l,hl,h₁,by linarith⟩

theorem period_margin (hκ : κ < 3 / 2) :
    ∃ l : ℝ, 0 < l ∧ l < 1 / 100 ∧ 2 * l ≤ 3 - 2 * κ := by
  obtain ⟨l,hl,hu⟩ := exists_between (lt_min (by norm_num : (0 : ℝ) < 1 / 100)
    (by linarith : 0 < (3 - 2 * κ) / 2))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu
  exact ⟨l,hl,h₁,by linarith⟩

end BeyondBox.SquareAssembly
