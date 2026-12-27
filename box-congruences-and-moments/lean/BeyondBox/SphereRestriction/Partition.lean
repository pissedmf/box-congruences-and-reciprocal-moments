module

public import BeyondBox.SphereRestriction.Local

/-!
# Global arclength restriction by partition into equal arcs
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

open Real

variable {d : ℕ} {R T K B : ℝ} {A : Finset (Fin d → ℤ)}

namespace UnitPath

/-- Sum the contribution of each of the `N` equal subintervals.
The bound is uniform in all frequencies and locations. -/
theorem partition_energy (γ : UnitPath d T K) (hT : 0 < T) (hK : 0 ≤ K)
    (N : ℕ) (hN : 0 < N) (hR : 0 ≤ R) (hscale : R * (T / N) ^ 2 ≤ 1 ∨ K = 0)
    (hA : ∀ n ∈ A, ∑ j, (n j : ℝ)^2 = R^2)
    (hB : 0 ≤ B) (hb : BandControl A B) (c : (Fin d → ℤ) → ℂ) :
    (∫ s in (0:ℝ)..T, ‖eigen A c (γ.y s)‖ ^ 2) ≤
      (T + N) * pathCost d K * B * energy A c := by
  let L : ℝ := T / N
  let a (i : ℕ) := L * i
  let f (s : ℝ) := ‖eigen A c (γ.y s)‖ ^ 2
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hL : 0 < L := by unfold L; positivity
  have ha : a 0 = 0 := by simp [a]
  have hend : a N = T := div_mul_cancel₀ T hN'.ne'
  have hs (i : ℕ) : a (i+1) = L + a i := by simp [a, mul_add, add_comm]
  have hc : Continuous f := by
    have hf := γ.continuous_eigen A c
    unfold f
    fun_prop
  have hi := intervalIntegral.sum_integral_adjacent_intervals (n := N) (a := a)
    (f := f) (μ := MeasureTheory.volume) (fun _ _ => hc.intervalIntegrable _ _)
  rw [ha, hend] at hi
  rw [← hi]
  calc
    _ ≤ ∑ _i ∈ range N, (L+1) * pathCost d K * B * energy A c := by
      refine sum_le_sum fun i hi => ?_
      have hai : 0 ≤ a i := mul_nonneg hL.le (Nat.cast_nonneg _)
      have haL : L + a i ≤ T := by
        rw [← hs, ← hend]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hi)) hL.le
      rw [hs]
      exact γ.local_energy hK hai hL haL hR hscale hA hB hb c
    _ = _ := by
      rw [Finset.sum_const, card_range, nsmul_eq_mul]
      have hNL : (N:ℝ) * L = T := mul_div_cancel₀ _ hN'.ne'
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_add, hNL, mul_one]

/-- Arclength restriction in squared norm. The choice of the partition depends
only on `T` and `R`, with no extra regularity cost. -/
theorem curve_energy (γ : UnitPath d T K) (hT : 0 < T) (hK : 0 ≤ K)
    (hR : 1 ≤ R) (hA : ∀ n ∈ A, ∑ j, (n j : ℝ)^2 = R^2)
    (hB : 0 ≤ B) (hb : BandControl A B) (c : (Fin d → ℤ) → ℂ) :
    (∫ s in (0:ℝ)..T, ‖eigen A c (γ.y s)‖ ^ 2) ≤
      (2*T+1) * √R * pathCost d K * B * energy A c := by
  let N := ⌈T * √R⌉₊
  have hr : 0 < R := by linarith
  have hN : T * √R ≤ N := Nat.le_ceil _
  have hN' : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hN
  have hscale : R * (T / N) ^ 2 ≤ 1 := by
    have hpow := pow_le_pow_left₀ (by positivity) hN 2
    rw [mul_pow, Real.sq_sqrt hr.le] at hpow
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (N:ℝ)^2), one_mul, mul_comm R]
    exact hpow
  have hsum : T + N ≤ (2*T+1) * √R := by
    have hs : 1 ≤ √R := by simpa using Real.sqrt_le_sqrt hR
    have hceil : (N : ℝ) < T * √R + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  refine (γ.partition_energy hT hK N (by exact_mod_cast hN') hr.le (.inl hscale)
    hA hB hb c).trans ?_
  have he := energy_nonneg A c
  have hc := (pathCost_pos d K).le
  gcongr

end UnitPath

/-- Straight segments have no loss in the number of arcs. -/
theorem segment_energy (p w : Fin d → ℝ) (hw : ∑ j, (w j)^2 = 1)
    (hR : 0 ≤ R) (hA : ∀ n ∈ A, ∑ j, (n j : ℝ)^2 = R^2)
    (hB : 0 ≤ B) (hb : BandControl A B) (c : (Fin d → ℤ) → ℂ) :
    (∫ s in (0:ℝ)..1, ‖eigen A c (fun j => p j + s * w j)‖ ^ 2) ≤
      2 * pathCost d 0 * B * energy A c := by
  simpa only [segment, Nat.cast_one, one_add_one_eq_two] using
    (segment p w hw).partition_energy zero_lt_one le_rfl 1 zero_lt_one hR (.inr rfl)
      hA hB hb c

end BeyondBox.SphereRestriction
