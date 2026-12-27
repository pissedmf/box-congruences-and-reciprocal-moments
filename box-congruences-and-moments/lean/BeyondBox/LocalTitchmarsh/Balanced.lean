module

public import BeyondBox.LocalTitchmarsh.Asymptotic

/-!
# The balanced triple with one modulus and real interval lengths
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open Real Filter

/-- The whole rectangle is a legitimate simultaneous choice even when the supremum
over all possible subrectangles need not be attained. -/
theorem Input.whole {ι β γ : Type*} [Fintype ι] [Nonempty ι] [Fintype β] [Fintype γ]
    {I : ι → Segment} {U : Finset ℕ} {B z : ℝ} {s : ℤ}
    (d : Input β γ 1 I s U B z) :
    |(∑ x ∈ grid I, mangoldtValue s (place 1 x)) - mainMass s 1 I| ≤
      (15 + 4 * blockConstant (Fintype.card ι) s.natAbs) * (realVolume I * B) := by
  let j : Subboxes I := ⟨I, fun _ => Set.Subset.rfl⟩
  let g (_ : ℕ) := j
  have h := budget_count (τ := Unit) (K := fun _ => d.K g) (J := fun _ => d.J g)
    (m := fun t : State 1 I => t.val none) (box := fun _ t => inside I (sides t.val))
    (label := mark U) (T := fun q _ => mainMass s q I) (fun _ => d.estimates g)
    (fun _ => d.read g) (fun _ hq _ => d.model.mass hq j)
  have hq : 1 ∈ Ico 1 (2 * 1 : ℕ) := by decide
  have he : Ico 1 (2 * 1 : ℕ) = {1} := by decide
  rw [he, sum_singleton, ciSup_const, Nat.cast_one, one_mul] at h
  unfold μ at h
  rw [sum_at_modulus (ambient_cover hq j)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith)
    (mul_nonneg (d.estimates g).volume.le (d.estimates g).rate))

def balancedBox (Y : ℝ) (hy : 0 < Y) (_ : Fin 3) : Segment :=
  ⟨Y, 2 * Y, hy, by linarith, true, false⟩

theorem balanced_volume (Y : ℝ) (hy : 0 < Y) : realVolume (balancedBox Y hy) = Y^3 := by
  have h : 2 * Y - Y = Y := by ring
  simp [realVolume, balancedBox, Segment.width, h]

theorem balanced_sizes {Y : ℝ} (hy : 0 < Y) (hlog : 3 ≤ log Y) :
    Sizes 1 (fun _ : Fin 3 => Y) (fun _ => 1/2) (balancedBox Y hy) 0 := by
  refine ⟨by decide, fun _ => hy, fun _ => by norm_num, fun _ => ?_,
    fun _ => le_rfl, fun _ => le_rfl, fun _ => ?_⟩
  · simp only [scale, prod_const, card_univ, Fintype.card_fin, Nat.cast_one, one_mul,
      log_pow, Nat.cast_ofNat, ← sqrt_eq_rpow]
    exact sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  · simp [balancedBox, Segment.width]
    linarith

theorem balanced_asymptotic {K : ℕ} (hk : 0 < K) {η ε : ℝ} (hη : 0 < η)
    (hsmall : 8 * η ≤ 1/2) (he : 9 * η < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop, ∀ (hy : 0 < Y)
      (β γ : Type) [Fintype β] [Fintype γ] (z : ℝ),
      Input β γ 1 (balancedBox Y hy) 1 (primesThrough (log (Y^3)) 0)
        (primaryRate K (fun _ : Fin 3 => 1/2) 0 η (log (Y^3))) z →
        |(∑ x ∈ grid (balancedBox Y hy), mangoldtValue 1 (place 1 x)) -
          Y^3 * series 3 1 1| ≤ c * Y^3 * (log Y) ^ (-(3:ℝ)/2 + ε) := by
  let a (_ : Fin 3) : ℝ := 1/2
  obtain ⟨b, hb, ht⟩ := rate_saving 1 hk (α := a) (ρ := 0) le_rfl hη
    (by linarith) (fun _ => by simpa [a] using hsmall) (fun _ => le_rfl)
    (ε := ε) (by norm_num; linarith)
  have heq : -(∑ i, a i) + Fintype.card (Fin 3) * (0:ℝ) + ε = -(3:ℝ)/2 + ε := by
    simp [a]
    ring
  rw [heq] at ht
  refine ⟨b * (3:ℝ) ^ (-(3:ℝ)/2 + ε), by positivity, ?_⟩
  have hL : Tendsto (fun Y : ℝ => log (Y ^ 3)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0))
  filter_upwards [hL.eventually ht, eventually_ge_atTop (1 : ℝ)] with Y h hY
  intro hy β γ _ _ z d
  have h₀ := d.whole
  rw [mainMass, balanced_volume, Fintype.card_fin] at h₀
  refine h₀.trans ((h (Y^3) (by positivity)).trans_eq ?_)
  rw [log_pow, Nat.cast_ofNat, mul_rpow (by norm_num : (0:ℝ) ≤ 3) (log_nonneg hY)]
  ring

end BeyondBox.LocalTitchmarsh
