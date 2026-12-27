module

public import BeyondBox.SphereRestriction.Orthogonality
public import BeyondBox.SphereRestriction.Trace

/-!
# Restriction via integer rounding and a derivative estimate
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

open Real

variable {ι : Type*}

/-- A finite exponential sum with real phases. -/
def packet (A : Finset ι) (c : ι → ℂ) (φ : ι → ℝ → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ A, c i * wave (φ i t)

/-- Squared energy of a coefficient vector on a finite set. -/
def energy (A : Finset ι) (c : ι → ℂ) : ℝ := ∑ i ∈ A, ‖c i‖ ^ 2

lemma energy_nonneg (A : Finset ι) (c : ι → ℂ) : 0 ≤ energy A c := by
  unfold energy
  positivity

private def modulate (c : ℂ) (k : ℤ) (φ : ℝ → ℝ) (s : ℝ) : ℂ :=
  c * wave (φ s - k*s)

private def variation (c : ℂ) (k : ℤ) (φ ψ : ℝ → ℝ) (s : ℝ) : ℂ :=
  modulate c k φ s * ((ψ s - (k:ℝ) : ℝ) * (2 * π * Complex.I) : ℂ)

private lemma modulate_deriv {φ ψ : ℝ → ℝ} {s : ℝ} (h : HasDerivAt φ (ψ s) s)
    (c : ℂ) (k : ℤ) : HasDerivAt (modulate c k φ) (variation c k φ ψ s) s := by
  have hm : HasDerivAt (fun s : ℝ => k*s) (k:ℝ) s := by
    simpa using (hasDerivAt_id' s).const_mul (k:ℝ)
  unfold variation modulate wave
  simpa only [Pi.sub_apply, mul_assoc] using!
    (((h.sub hm).ofReal_comp.mul_const (2 * π * Complex.I)).cexp.const_mul c)

private lemma norm_variation {φ ψ : ℝ → ℝ} {s D : ℝ} (c : ℂ) (k : ℤ)
    (h : |ψ s - k| ≤ D) :
    ‖variation c k φ ψ s‖ ≤ 2 * π * D * ‖c‖ := by
  simp only [variation, modulate, norm_mul, norm_wave, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, Complex.norm_two, abs_of_pos Real.pi_pos, mul_one]
  calc
    _ ≤ ‖c‖ * (D * (2 * π)) := by gcongr
    _ = _ := by ring

/-- If each phase velocity stays within `D` of its assigned integer frequency,
the restriction cost in squared norm is linear in the frequency multiplicity. -/
theorem packet_energy (A : Finset ι) (c : ι → ℂ) (φ ψ : ι → ℝ → ℝ)
    (k : ι → ℤ) {B D : ℝ} (hB : 0 ≤ B)
    (hm : ∀ j : ℤ, ((A.filter (fun i => k i = j)).card : ℝ) ≤ B)
    (hp : ∀ i, Continuous (φ i)) (hq : ∀ i, Continuous (ψ i))
    (hd : ∀ i ∈ A, ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt (φ i) (ψ i s) s)
    (hv : ∀ i ∈ A, ∀ s ∈ Set.Icc (0:ℝ) 1, |ψ i s - k i| ≤ D) :
    (∫ t in (0:ℝ)..1, ‖packet A c φ t‖ ^ 2) ≤
      2 * (1 + (2 * π * D) ^ 2) * B * energy A c := by
  let z (s : ℝ) (i : ι) := modulate (c i) (k i) (φ i) s
  let dz (s : ℝ) (i : ι) := variation (c i) (k i) (φ i) (ψ i) s
  let F (t s : ℝ) := series A k (z s) t
  let G (t s : ℝ) := series A k (dz s) t
  have hf : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F series z modulate
    fun_prop
  have hg : Continuous (Function.uncurry G) := by
    unfold Function.uncurry G series dz variation modulate
    fun_prop
  have hder (t : ℝ) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (F t) (G t s) s := by
    refine HasDerivAt.fun_sum (u := A) (A := fun i u => z u i * wave (k i * t))
      (A' := fun i => dz s i * wave (k i * t)) ?_
    intro i hi
    exact (modulate_deriv (hd i hi s hs) (c i) (k i)).mul_const _
  have hx : (∫ t in (0:ℝ)..1, ‖F t 0‖ ^ 2) ≤ B * energy A c := by
    simpa only [F, z, energy, modulate, norm_mul, norm_wave, mul_one]
      using series_energy A k (z 0) hm
  have hy (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      (∫ t in (0:ℝ)..1, ‖G t s‖ ^ 2) ≤ B * ((2 * π * D) ^ 2 * energy A c) := by
    refine (series_energy A k (dz s) hm).trans (mul_le_mul_of_nonneg_left ?_ hB)
    unfold energy
    rw [Finset.mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_variation _ _ (hv i hi s hs)) _
  have he (t : ℝ) : packet A c φ t = F t t := by
    refine sum_congr rfl fun i _ => ?_
    dsimp [z, modulate]
    rw [mul_assoc, ← wave_add, sub_add_cancel]
  simp_rw [he]
  exact (trace_estimate hf hg hder hx hy).trans_eq (by ring)

end BeyondBox.SphereRestriction
