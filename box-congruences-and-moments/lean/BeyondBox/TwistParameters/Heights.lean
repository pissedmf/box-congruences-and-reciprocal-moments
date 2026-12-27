module

public import BeyondBox.TwistKummer.Supported
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The high-parameter error and the two changes of scale
-/

@[expose] public section

noncomputable section

open Finset Real Filter Asymptotics
open scoped Classical

namespace BeyondBox.TwistParameters

variable {V : Type*} {accepted : ℝ → Finset V} {height twist : V → ℝ}
  {β c m B δ : ℝ} {n : ℕ}

/-- High vectors have a power-saving count at every enlarged scale. -/
def HeightSaving {V : Type*} (accepted : ℝ → Finset V) (height : V → ℝ) (β : ℝ) :=
  ∀ ξ : ℝ, 0 < ξ → ∃ η : ℝ, 0 < η ∧
    (fun X : ℝ => (((accepted X).filter fun v => X ^ (β/2 + ξ) < height v).card : ℝ))
      =O[atTop] (fun X => X ^ (β - η))

/-- Transfer the high-vector part of the radical estimate from T to X. -/
theorem slack_high (h : TwistKummer.HighTail n height twist)
    (hb : 0 < β) (hn : β * (n : ℝ) = 2)
    (ht : ∀ X, ∀ v ∈ accepted X, twist v ≤ X) :
    HeightSaving accepted height β := by
  intro ξ hξ
  let d := 2 * ξ / β
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨η, hη, hs⟩ := h d hd
  let S (T : ℝ) := (accepted (T^n)).filter fun v => T ^ (1+d) < height v
  have hu := hs S (Eventually.of_forall fun T v hv =>
    ⟨ht _ _ (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩)
  have ho := hu.comp_tendsto (tendsto_rpow_atTop (show 0 < β/2 by positivity))
  obtain ⟨K, hk⟩ := ho.bound
  refine ⟨β/2*η, by positivity, IsBigO.of_bound K ?_⟩
  filter_upwards [hk, eventually_gt_atTop (0:ℝ)] with X hx hX
  have h1 : β/2 * (n:ℝ) = 1 := by linarith
  have h2 : β/2 * (1+d) = β/2 + ξ := by unfold d; field_simp
  simp only [Function.comp_apply, S] at hx
  rw [← Real.rpow_mul_natCast hX.le, h1, Real.rpow_one,
    ← Real.rpow_mul hX.le _ (1+d), h2, ← Real.rpow_mul hX.le,
    show β/2 * (2-η) = β - β/2 * η by ring] at hx
  exact hx

/-- In the binding case the maximal degree bounds every successful vector. -/
theorem binding_high (h : ∀ᶠ X in atTop, ∀ v ∈ accepted X, height v ≤ B * X ^ (β/2)) :
    HeightSaving accepted height β := by
  intro ξ hξ
  refine ⟨1, zero_lt_one, IsBigO.of_bound 1 ?_⟩
  filter_upwards [h, eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop hξ).eventually (eventually_ge_atTop B)] with X hu hx hv
  have he : (accepted X).filter (fun v => X ^ (β/2 + ξ) < height v) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro v hmem
    apply not_lt_of_ge
    rw [Real.rpow_add hx, mul_comm]
    exact (hu _ hmem).trans (mul_le_mul_of_nonneg_right hv (by positivity))
  simp [he]

/-- If the parameter box grows more slowly than the height threshold then
all point tests are automatic, uniformly over that box. -/
theorem slack_tests {I : Type*} {u : V → I → ℝ}
    (hp : ∀ v, 0 < height v)
    (hu : ∀ v i, 2 * u v i ≤ m * log (height v) + B)
    (hm : 0 ≤ m) (hs : m * (β/2 + δ/4) < 2*c) :
    ∀ᶠ X : ℝ in atTop, ∀ v, height v ≤ X ^ (β/2 + δ/4) →
      ∀ i, u v i ≤ c * log X := by
  have hq : 0 < 2*c - m * (β/2 + δ/4) := sub_pos.mpr hs
  filter_upwards [eventually_gt_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (B / (2*c - m * (β/2 + δ/4))))] with X hx hlog
  intro v hv i
  have h1 := Real.log_le_log (hp v) hv
  rw [Real.log_rpow hx] at h1
  linarith [(div_le_iff₀ hq).mp hlog, mul_le_mul_of_nonneg_left h1 hm, hu v i]

/-- Before changing variables one must retain the candidate square. -/
lemma form_cut {X F d : ℝ} {s : ℕ} (hs : 0 < s)
    (hf : |F| = d * (s : ℝ)^2) :
    d ≤ X ↔ |F| ≤ X * (s : ℝ)^2 := by
  rw [hf, mul_le_mul_iff_left₀ (by positivity : 0 < (s : ℝ)^2)]

lemma critical_cut {X F d : ℝ} {s : ℕ} (hs : 0 < s)
    (hf : |F| = d * (s : ℝ)^2) (hX : 0 < X) (hn : β * (n : ℝ) = 2) :
    d ≤ X ↔ |F| / (X ^ (β/2)) ^ n ≤ (s : ℝ)^2 := by
  rw [form_cut hs hf, ← Real.rpow_mul_natCast hX.le,
    show β/2 * (n:ℝ) = 1 by linarith, Real.rpow_one, div_le_iff₀ hX, mul_comm X]

/-- Strictly below the transition, the homogeneous form on a fixed scaled disk
already meets the twist test. -/
lemma strict_cut (h : β * (n:ℝ) < 2) (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ F d : ℝ, ∀ s : ℕ, 0 < s → |F| = d * (s : ℝ)^2 →
      |F| ≤ C * (X ^ (β/2)) ^ n → d ≤ X := by
  have hd : 0 < 1 - β/2 * (n:ℝ) := by linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop C)] with X hx hu
  intro F d s hs hf hF
  rw [form_cut hs hf]
  have h1 : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  refine hF.trans (le_trans ?_ (le_mul_of_one_le_right hx.le (one_le_pow₀ h1)))
  rw [← Real.rpow_mul_natCast hx.le]
  refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]

end BeyondBox.TwistParameters
