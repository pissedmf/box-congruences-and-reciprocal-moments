module

public import BeyondBox.SphereRestriction.Paths
public import BeyondBox.SphereRestriction.Modulation

/-!
# One scale of restriction via tangent frequency rounding
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

open Real

variable {d : ℕ} {R T K B L a : ℝ} {A : Finset (Fin d → ℤ)}

/-- A fixed-frequency-set version of the band hypothesis. -/
def BandControl (A : Finset (Fin d → ℤ)) (B : ℝ) : Prop :=
  ∀ (H b : ℝ) (w : Fin d → ℝ) (S : Finset (Fin d → ℤ)), 0 ≤ H →
    (∑ j, w j ^ 2) = 1 → S ⊆ A → (∀ n ∈ S, |pair w n - b| ≤ H) →
    (S.card : ℝ) ≤ B * (1 + H)

private lemma floor_error (x : ℝ) : |x - (⌊x⌋ : ℝ)| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one x]

/-- On an arc of length `L`, rounding the scaled tangent frequencies costs
one band of half-width `1/L` for each Fourier mode. -/
lemma BandControl.rounded (hb : BandControl A B) (hL : 0 < L)
    {w : Fin d → ℝ} (hw : ∑ j, w j ^ 2 = 1) (j : ℤ) :
    ((A.filter (fun n => ⌊L * pair w n⌋ = j)).card : ℝ) ≤ B * (1 + 1/L) := by
  refine hb (1/L) (j/L) w _ (by positivity) hw (filter_subset _ _) ?_
  intro n hn
  have hj := (mem_filter.mp hn).2
  have he := floor_error (L * pair w n)
  rw [hj] at he
  rw [← mul_le_mul_iff_right₀ hL]
  have hle : L * |pair w n - j/L| = |L * pair w n - j| := by
    calc
      _ = |L * (pair w n - j/L)| := by rw [abs_mul, abs_of_pos hL]
      _ = _ := by rw [mul_sub, mul_div_cancel₀ _ hL.ne']
  rwa [hle, mul_one_div_cancel hL.ne']

/-- Squared norm cost per arc before inserting the band estimate. -/
def pathCost (d : ℕ) (K : ℝ) : ℝ := 2 * (1 + (2 * π * (1 + d * K)) ^ 2)

lemma pathCost_pos (d : ℕ) (K : ℝ) : 0 < pathCost d K := by
  unfold pathCost
  positivity

private lemma shifted_time (ha : 0 ≤ a) (hL : 0 < L) (haL : L + a ≤ T)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : L*s+a ∈ Set.Icc (0:ℝ) T := by
  exact ⟨add_nonneg (mul_nonneg hL.le hs.1) ha,
    (add_le_add_left (mul_le_of_le_one_right hL.le hs.2) _).trans haL⟩

namespace UnitPath

variable (γ : UnitPath d T K)

private lemma velocity_error (hK : 0 ≤ K) (ha : 0 ≤ a) (hL : 0 < L)
    (haL : L + a ≤ T) (hR : 0 ≤ R) (hscale : R * L ^ 2 ≤ 1 ∨ K = 0)
    {n : Fin d → ℤ} (hn : ∑ j, (n j : ℝ)^2 = R^2)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |L * pair (γ.v (L*s+a)) n - (⌊L * pair (γ.v a) n⌋ : ℝ)| ≤ 1 + d * K := by
  have h := γ.projected_velocity hn hR hK (shifted_time ha hL haL hs)
    (show a ∈ Set.Icc (0:ℝ) T from ⟨ha, by linarith⟩)
  rw [add_sub_cancel_right, abs_of_nonneg (mul_nonneg hL.le hs.1)] at h
  have hsmall : K * (R * L ^ 2) ≤ K := by
    rcases hscale with hscale | hscale
    · exact mul_le_of_le_one_right hK hscale
    · simp [hscale]
  have hdiff : |L * pair (γ.v (L*s+a)) n - L * pair (γ.v a) n| ≤ d * K := by
    rw [← mul_sub, abs_mul, abs_of_pos hL]
    calc
      _ ≤ L * (d * (K * (L*s) * R)) := mul_le_mul_of_nonneg_left h hL.le
      _ ≤ L * (d * (K * L * R)) := by gcongr; exact mul_le_of_le_one_right hL.le hs.2
      _ = d * (K * (R * L ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _)
  have herr := floor_error (L * pair (γ.v a) n)
  exact (abs_sub_le _ (L * pair (γ.v a) n) _).trans
    ((add_le_add hdiff herr).trans_eq (add_comm _ _))

/-- A local restriction estimate under the curvature-scale condition. -/
theorem local_energy (hK : 0 ≤ K) (ha : 0 ≤ a) (hL : 0 < L)
    (haL : L + a ≤ T) (hR : 0 ≤ R) (hscale : R * L ^ 2 ≤ 1 ∨ K = 0)
    (hA : ∀ n ∈ A, ∑ j, (n j : ℝ)^2 = R^2)
    (hB : 0 ≤ B) (hb : BandControl A B) (c : (Fin d → ℤ) → ℂ) :
    (∫ s in a..L+a, ‖eigen A c (γ.y s)‖ ^ 2) ≤
      (L+1) * pathCost d K * B * energy A c := by
  let φ (n : Fin d → ℤ) (s : ℝ) := pair (γ.y (L*s+a)) n
  let ψ (n : Fin d → ℤ) (s : ℝ) := L * pair (γ.v (L*s+a)) n
  let k (n : Fin d → ℤ) := ⌊L * pair (γ.v a) n⌋
  have hvel := γ.velocity
  have hpos := γ.position
  have hv := γ.speed a ⟨ha, by linarith⟩
  have h := packet_energy A c φ ψ k (B := B * (1 + 1/L)) (D := 1 + d * K)
    (by positivity) (hb.rounded hL hv)
    (by intro n; unfold φ pair; fun_prop) (by intro n; unfold ψ pair; fun_prop)
    (fun n _ _ hs => γ.phase_deriv n (shifted_time ha hL haL hs))
    (fun n hn _ hs => γ.velocity_error hK ha hL haL hR hscale (hA n hn) hs)
  have he := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
    (fun s => ‖eigen A c (γ.y s)‖ ^ 2) L a
  rw [smul_eq_mul, mul_zero, zero_add, mul_one] at he
  rw [← he]
  exact (mul_le_mul_of_nonneg_left h hL.le).trans_eq (by
    unfold pathCost
    field_simp)

end UnitPath

end BeyondBox.SphereRestriction
