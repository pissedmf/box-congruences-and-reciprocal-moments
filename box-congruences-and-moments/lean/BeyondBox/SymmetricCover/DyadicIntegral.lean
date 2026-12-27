module

public import BeyondBox.SymmetricCover.Borel
public import BeyondBox.SymmetricCover.WeightedCells
public import BeyondBox.SymmetricCover.ExactWeight

/-!
# The two-adic weighted integral from its actual Haar cells
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Measure
open scoped Classical

namespace BeyondBox.SymmetricCover

open scoped ENNReal PadicBorel

theorem dyadic_prime : Prime (2 : ℤ_[2]) := by
  simpa using (PadicInt.prime_p : Prime ((2 : ℕ) : ℤ_[2]))

theorem dyadic_residues : oddResidual ℤ_[2] := by
  intro z
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h (PadicInt.toZModPow 1 z) with hz | hz
  · left
    have he := (padic_ball_fibre 0 z 1).mpr (by rw [map_zero]; exact hz)
    simpa [ball] using he
  · right
    have he := (padic_ball_fibre 1 z 1).mpr (by rw [map_one]; exact hz)
    simpa [ball] using he

def evenOdd := ball (2 : ℤ_[2]) 0 1 ×ˢ unitSet (2 : ℤ_[2])
def oddFour := unitSet (2 : ℤ_[2]) ×ˢ ball (2 : ℤ_[2]) 0 2
def oddTwice := unitSet (2 : ℤ_[2]) ×ˢ (ball (2 : ℤ_[2]) 0 1 \ ball 2 0 2)

def dyadicShell (n : ℕ) :=
  slopeContribution 2 (shell 2 0 (n + 3)) (4 * (n + 3) - indexThree (n + 3))

def dyadicTable (z : ℤ_[2] × ℤ_[2]) :=
  contribution evenOdd 1 z + contribution oddTwice 1 z +
    contribution oddFour (2 ^ (6 / 7 : ℝ)) z + ∑' n, dyadicShell n z

variable
    (μ : Measure ℤ_[2]) [IsProbabilityMeasure μ] [IsAddRightInvariant μ]

theorem dyadic_basic :
    IntegralEq (μ.prod μ) (contribution evenOdd 1) (1 / 4) ∧
    IntegralEq (μ.prod μ) (contribution oddTwice 1) (1 / 8) ∧
    IntegralEq (μ.prod μ) (contribution oddFour (2 ^ (6 / 7 : ℝ))) (2 ^ (6 / 7 : ℝ) / 8) := by
  have h₁ : MeasurableSet (ball (2 : ℤ_[2]) 0 1) := by
    simpa using (padic_ball_measurable (0 : ℤ_[2]) 1)
  have h₂ : MeasurableSet (ball (2 : ℤ_[2]) 0 2) := by
    simpa using (padic_ball_measurable (0 : ℤ_[2]) 2)
  have hu : MeasurableSet (unitSet (2 : ℤ_[2])) := by
    simpa using (unitSet_measurable (q := 2))
  have e₁ : μ.real (ball (2 : ℤ_[2]) 0 1) = 1 / 2 := by
    convert padic_residue_mass μ 0 1 using 1; norm_num
  have e₂ : μ.real (ball (2 : ℤ_[2]) 0 2) = 1 / 4 := by
    convert padic_residue_mass μ 0 2 using 1; norm_num
  have eu : μ.real (unitSet (2 : ℤ_[2])) = 1 / 2 := by
    convert unit_mass μ using 1; norm_num
  have ep (s t : Set ℤ_[2]) :
      (μ.prod μ).real (s ×ˢ t) = μ.real s * μ.real t := by
    rw [measureReal_def, prod_prod, ENNReal.toReal_mul]
    rfl
  have es : ball (2 : ℤ_[2]) 0 2 ⊆ ball 2 0 1 :=
    fun _ h => dvd_trans (pow_dvd_pow _ (by decide)) h
  refine ⟨?_, ?_, ?_⟩
  · have he := IntegralEq.contribution (μ := μ.prod μ) (h₁.prod hu) zero_le_one
    rw [ep, e₁, eu] at he
    norm_num at he
    exact he
  · have he := IntegralEq.contribution (μ := μ.prod μ) (hu.prod (h₁.diff h₂)) zero_le_one
    rw [ep, measureReal_sdiff es h₂, e₁, e₂, eu] at he
    norm_num at he
    exact he
  · have he := IntegralEq.contribution (μ := μ.prod μ) (hu.prod h₂)
      (show (0 : ℝ) ≤ 2 ^ (6 / 7 : ℝ) by positivity)
    rw [ep, eu, e₂] at he
    exact he.congr (fun _ => rfl) (by ring)

theorem dyadic_shell_integral (n : ℕ) :
    IntegralEq (μ.prod μ) (dyadicShell n)
      (weighted 2 (n + 3) (4 * (n + 3) - indexThree (n + 3))) := by
  have hc (m : ℕ) (hm : 2 ≤ m) : Cylinder (2 : ℤ_[2]) (circle 2 0 (m + 1)) := by
    obtain ⟨he, -⟩ := dyadic_decomposition dyadic_prime hm
    rw [he]
    exact .union (.residue _ _) (.residue _ _)
  have hs : Cylinder ((2 : ℕ) : ℤ_[2]) (shell 2 0 (n + 3)) := by
    rw [shell_eq dyadic_prime]
    exact (hc (n + 2) (by omega)).diff (hc (n + 3) (by omega))
  have he : (1 - ((2 : ℕ) : ℝ)⁻¹) * (slopeLaw μ).mass (shell 2 0 (n + 3)) =
      1 * (((2 : ℕ) : ℝ)⁻¹) ^ (n + 3) := by
    have h := dyadic_mass (slopeLaw μ) dyadic_prime (by omega : 2 ≤ n + 2)
    norm_num at h ⊢
    exact h
  have hh := slope_residue_integral (l := 4 * (n + 3) - indexThree (n + 3)) μ hs 1 he
  rw [one_mul] at hh
  exact hh

theorem dyadic_table_integral : IntegralEq (μ.prod μ) dyadicTable rawTwo := by
  obtain ⟨h₁, h₂, h₃⟩ := dyadic_basic μ
  have h₄ := IntegralEq.tsum (dyadic_shell_integral μ)
    (dyadic_tail (by norm_num : (1 : ℝ) < 2)).summable
  exact (((h₁.add h₂).add h₃).add h₄).congr (fun _ => rfl) (by unfold rawTwo; ring)

end BeyondBox.SymmetricCover
