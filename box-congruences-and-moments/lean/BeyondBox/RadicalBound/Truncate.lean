module

public import BeyondBox.RadicalBound.Square

/-!
# Truncating the height and square part using the simultaneous count
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open Real

variable {A : Type*} {height : A → ℝ} {F kernel m : A → ℕ} {n j : ℕ}

/-- Uniform counting with a power saving against a given main exponent.
The condition is quantified over all finite subfamilies. -/
def Saving (j : ℕ) (P : ℝ → A → Prop) : Prop :=
  ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ S : Finset A,
    (∀ x ∈ S, P T x) → (S.card : ℝ) ≤ C * T ^ ((j : ℝ) - κ)

theorem Saving.finite {P : ℝ → A → Prop} (hs : Saving j P) (T : ℝ) (hT : 1 ≤ T) :
    {x | P T x}.Finite := by
  obtain ⟨κ, C, -, -, h⟩ := hs
  exact finite_of_card_bound (h T hT)

/-- Apply the two-parameter estimate with a polynomial height cap and
a strict gain on the score. No partition into shells is needed. -/
theorem Density.saving (hd : Density height F n j) (hj : 0 < j)
    {P : ℝ → A → Prop} {B D M γ : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hγ : 0 < γ)
    (h : ∀ (T : ℝ), 1 ≤ T → ∀ x, P T x →
      log (height x) ≤ B + M * log T ∧
      score height F n j x ≤ D + ((j : ℝ) - γ) * log T) :
    Saving j P := by
  let a := min (j : ℝ) γ
  have ha : 0 < a := lt_min (by exact_mod_cast hj) hγ
  let ε := a / (2 * (M + 1))
  have he : 0 < ε := by unfold ε; positivity
  have hmul : ε * (M + 1) = a / 2 := by
    have hm : M + 1 ≠ 0 := by positivity
    unfold ε
    field_simp
  obtain ⟨C, hC, hcount⟩ := hd ε he
  refine ⟨a / 2, C * exp (D + ε * B), by positivity, by positivity,
    fun T hT S hs => ?_⟩
  have ht := Real.log_nonneg hT
  have hsub : 0 ≤ (j : ℝ) - a := sub_nonneg.mpr (min_le_left _ _)
  have hb := hcount (B + M * log T) (D + ((j : ℝ) - a) * log T)
    (by positivity) (by positivity) S (fun x hx => by
      obtain ⟨hx₁, hx₂⟩ := h T hT x (hs x hx)
      refine ⟨hx₁, hx₂.trans ?_⟩
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (sub_le_sub_left (min_le_right _ _) _) ht) _)
  apply hb.trans
  rw [mul_assoc, Real.rpow_def_of_pos (by linarith : 0 < T), ← exp_add]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [exp_le_exp]
  linarith only [congrArg (fun t => t * log T) hmul, mul_nonneg he.le ht]

/-- Power saving for parameters above the height cutoff, for any fixed
positive exponent increment. -/
theorem Density.high_tail (hd : Density height F n j) (hp : Pointwise height F n j)
    (g : Growth height F n) (hf : ∀ x, F x = kernel x * m x ^ 2)
    (hj : 0 < j) (hn : 2 * j < n) {δ : ℝ} (hδ : 0 < δ) :
    Saving j (fun T x => T ^ (1 + δ) < height x ∧ (kernel x : ℝ) ≤ T ^ (n : ℝ)) := by
  obtain ⟨B, hB, hcap⟩ := g.log_height_cutoff hf hn hp
  have hgap : 0 < (n : ℝ) / 2 - j := by
    have hn' : (2 : ℝ) * j < n := by exact_mod_cast hn
    linarith
  refine hd.saving hj hB (div_nonneg g.nonneg (by norm_num : (0 : ℝ) ≤ 2)) (M := 2 * n) (by positivity)
    (mul_pos hδ hgap) ?_
  intro T hT x hx
  obtain ⟨hlo, hker⟩ := hx
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hk : 0 < (kernel x : ℝ) := by exact_mod_cast (g.factors_pos hf x).1
  have hker' := (le_rpow_iff_log_le hk ht).mp hker
  have hlo' := (rpow_le_iff_le_log ht (g.height_pos x)).mp hlo.le
  constructor
  · linarith only [hcap x, hker']
  · linarith only [hker', g.score_kernel (j := j) hf x, mul_le_mul_of_nonneg_left hlo' hgap.le]

/-- All parameters below the height cutoff with a large square part.
The bound is independent of the kernel, including kernels above the target. -/
theorem Density.large_squares (hd : Density height F n j) (g : Growth height F n)
    (hf : ∀ x, F x = kernel x * m x ^ 2) (hj : 0 < j) {α δ : ℝ}
    (hδ : 0 ≤ δ) (hα : (j : ℝ) * δ < α) :
    Saving j (fun T x => height x ≤ T ^ (1 + δ) ∧ T ^ α < (m x : ℝ)) := by
  refine hd.saving hj (le_refl 0) g.nonneg (M := 1 + δ) (by positivity)
    (sub_pos.mpr hα) ?_
  intro T hT x hx
  obtain ⟨hhi, hsq⟩ := hx
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hm : 0 < (m x : ℝ) := by exact_mod_cast (g.factors_pos hf x).2
  have hsq' := (rpow_le_iff_le_log ht hm).mp hsq.le
  have hhi' := (le_rpow_iff_log_le (g.height_pos x) ht).mp hhi
  constructor
  · simpa only [zero_add] using hhi'
  · linarith only [hsq', g.score_square (j := j) hf x,
      mul_le_mul_of_nonneg_left hhi' (Nat.cast_nonneg (α := ℝ) j)]

/-- The two cuts in the manuscript with its numerical choices. -/
theorem Density.truncate (hd : Density height F n j) (hp : Pointwise height F n j)
    (g : Growth height F n) (hf : ∀ x, F x = kernel x * m x ^ 2)
    (hj : 0 < j) (hj' : j ≤ 2) (hn : 2 * j < n) :
    Saving j (fun T x => T ^ (1 + 1/400 : ℝ) < height x ∧ (kernel x : ℝ) ≤ T ^ (n : ℝ)) ∧
    Saving j (fun T x => height x ≤ T ^ (1 + 1/400 : ℝ) ∧ T ^ (1/100 : ℝ) < (m x : ℝ)) := by
  refine ⟨hd.high_tail hp g hf hj hn (by norm_num),
    hd.large_squares g hf hj (by norm_num) ?_⟩
  have hl : (j : ℝ) ≤ 2 := by exact_mod_cast hj'
  linarith

end BeyondBox.RadicalBound
