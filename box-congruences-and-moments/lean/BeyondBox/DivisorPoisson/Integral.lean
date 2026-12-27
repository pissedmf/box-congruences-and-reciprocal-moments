module

public import BeyondBox.DivisorPoisson.Suppression
public import BeyondBox.DivisorPoisson.PatternCost
public import BeyondBox.DivisorPoisson.BandMoment
public import BeyondBox.DigitMatrix.Volume
public import BeyondBox.RandomOscillation.Cover

/-!
# Paying the profile volume from the surviving Poisson factors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open MeasureTheory Real Filter DivisorProfile RandomOscillation

namespace Rates

variable {r k : ℕ} {b C : ℝ} (p : DivisorPoisson.Rates r b C)

theorem covered (hJ : p.m+24 ≤ p.depth k)
    {F : (Fin p.m → ℝ) → ℝ} (hF : ∀ ξ, 0 ≤ F ξ)
    {s : Finset (Fin (p.depth k))} (hs : s.card * (p.m+24) ≤ p.depth k)
    (h : ∀ ξ, (∀ i, ξ i ∈ bandSet k) →
      F ξ ≤ ∏ j ∈ p.active (p.depth k) \ s, p.decay (p.codim (p.profile ξ j)) ^ p.d)
    {K : ℝ} (hK : 0 < K)
    {ps : Finset (Fin (p.depth k) → Submodule ℝ (Fin p.m → ℝ))}
    (hcard : (ps.card : ℝ) ≤ K * (1 + (p.depth k : ℝ))^p.m)
    (hprof : ∀ ξ, p.profile ξ ∈ ps)
    (hvol : ∀ a ∈ ps,
      volume.real {ξ : Fin p.m → ℝ | (∀ i, |ξ i| ≤ 2 * 2^k) ∧ p.profile ξ = a} ≤
        K * exp (p.A * ((∑ j, p.codim (a j) : ℕ) : ℝ))) :
    (∫ ξ, F ξ ∂bandProduct k p.m) ≤
      K * (1 + (p.depth k : ℝ))^p.m * (K * exp (-20*p.A*p.depth k)) := by
  let T := Fin (p.depth k) → Submodule ℝ (Fin p.m → ℝ)
  let Q (a : T) := ((∑ j, p.codim (a j) : ℕ) : ℝ)
  let D (a : T) := exp (-(p.A * (Q a + 20*p.depth k)))
  let W (a : T) := {ξ : Fin p.m → ℝ | (∀ i, |ξ i| ≤ 2 * 2^k) ∧ p.profile ξ = a}
  have hw (a : T) (ha : a ∈ ps) :
      (bandProduct k p.m).real (W a) * D a ≤ K * exp (-20*p.A*p.depth k) := by
    have hf : volume (W a) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (DigitMatrix.profile_volume_le (columns p.m r) p.Apos.le (p.radius_upper k) a)
    refine (mul_le_mul_of_nonneg_right ((bandProduct_real_le k hf).trans (hvol a ha))
      (exp_pos _).le).trans ?_
    change K * exp (p.A * Q a) * D a ≤ _
    unfold D
    rw [mul_assoc, ← exp_add]
    exact le_of_eq (by congr 2; ring)
  have hmaj : ∀ᵐ ξ ∂bandProduct k p.m,
      F ξ ≤ 0 ∨ ∃ a ∈ ps, ξ ∈ W a ∧ F ξ ≤ D a := by
    filter_upwards [bandProduct_ae k p.m] with ξ hξ
    refine Or.inr ⟨p.profile ξ, hprof ξ, ⟨?_, rfl⟩, ?_⟩
    · intro i
      rw [mul_comm, ← pow_succ]
      exact (hξ i).2
    · exact (h ξ hξ).trans (p.retained_product hJ hs
        (fun j => p.codim (p.profile ξ j)) (fun _ => Nat.sub_le _ _))
  have hi := integral_le_cover ps W D le_rfl hF
    (fun _ => (exp_pos _).le) hw hmaj
  rw [mul_zero, zero_add] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right hcard (by positivity))

theorem eventually_covered :
    ∀ᶠ k : ℕ in atTop, ∀ {F : (Fin p.m → ℝ) → ℝ}, (∀ ξ, 0 ≤ F ξ) →
      ∀ s : Finset (Fin (p.depth k)), s.card * (p.m+24) ≤ p.depth k →
      (∀ ξ, (∀ i, ξ i ∈ bandSet k) →
        F ξ ≤ ∏ j ∈ p.active (p.depth k) \ s, p.decay (p.codim (p.profile ξ j)) ^ p.d) →
      (∫ ξ, F ξ ∂bandProduct k p.m) ≤ (((2:ℝ)^k)^12)⁻¹ := by
  obtain ⟨K,hK,hgeom⟩ := DigitMatrix.profile_volume (columns p.m r) p.Apos.le
  filter_upwards [p.total_absorption K,
    p.depth_atTop.eventually (eventually_ge_atTop (p.m+24))] with k htot hJ
  intro F hF s hs h
  obtain ⟨ps, hc, hp, hv⟩ := hgeom (p.depth k) (2^k) (by positivity) (p.radius_upper k)
  exact (p.covered hJ hF hs h hK hc hp hv).trans htot

theorem eventually_moment :
    ∀ᶠ k : ℕ in atTop, ∀ {P : Blocks (p.depth k)} {X : ℝ}, p.Twisted P X →
      ∀ s : Finset (Fin (p.depth k)), s.card * (p.m+24) ≤ p.depth k →
      ∀ x : ℝ,
      (∫ v in p.pattern P s, ‖band k (modelFT P r X v) x‖ ^ p.m ∂independent P) ≤
        (((2:ℝ)^k)^12)⁻¹ := by
  filter_upwards [p.eventually_covered] with k hk
  intro P X h s hs x
  exact (moment_of_shift _ p.even (model_shift P r X)
    (measurable_countable_shift (model_shift P r X)) k x).trans
    (hk (fun ξ => G_nonneg _ _ ξ) s hs (p.pattern_G h s))

end Rates

end BeyondBox.DivisorPoisson
