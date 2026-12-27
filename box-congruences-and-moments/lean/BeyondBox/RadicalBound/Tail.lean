module

public import BeyondBox.RadicalBound.Truncate

/-!
# Multiplicative radical estimates and the finite parameter sets
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open Real

variable {A : Type*} {height : A → ℝ} {F : A → ℕ} {n j : ℕ}

/-- A stronger form of the dyadic radical estimate. The lower height cutoff
is unnecessary and the threshold may be any positive real. -/
theorem Density.ball (hd : Density height F n j) (g : Growth height F n)
    (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H Y : ℝ, 1 ≤ H → 0 < Y → ∀ S : Finset A,
      (∀ x ∈ S, height x ≤ H ∧ Y ≤ weight height F n x) →
      (S.card : ℝ) ≤ C * H ^ ε * (1 + H ^ j / Y) := by
  obtain ⟨C, hc, hcount⟩ := hd ε he
  refine ⟨C, hc, fun H Y hH hY S hs => ?_⟩
  have hH₀ := lt_of_lt_of_le zero_lt_one hH
  have hb : 1 ≤ 1 + H ^ j / Y := le_add_of_nonneg_right (by positivity)
  have h := hcount (log H) (log (1 + H ^ j / Y)) (log_nonneg hH)
    (log_nonneg hb) S (fun x hx => by
      obtain ⟨h₁, h₂⟩ := hs x hx
      have hu := log_le_log (g.height_pos x) h₁
      have hw := log_le_log hY h₂
      rw [g.log_weight (j := j)] at hw
      have hv := log_le_log (by positivity : 0 < H ^ j / Y)
        (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))
      rw [log_div (pow_pos hH₀ _).ne' hY.ne', log_pow] at hv
      exact ⟨hu, by linarith only [hv, hw,
        mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) j)]⟩)
  rw [exp_add, exp_log (lt_of_lt_of_le zero_lt_one hb)] at h
  rw [rpow_def_of_pos hH₀, mul_comm (log H) ε]
  exact h.trans_eq (by ring)

/-- The small radical estimate in the normalization of the manuscript. -/
theorem Density.dyadic (hd : Density height F n j) (g : Growth height F n)
    (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H Y : ℝ, 2 ≤ H → 1 ≤ Y → ∀ S : Finset A,
      (∀ x ∈ S, H ≤ height x ∧ height x < 2 * H ∧ Y ≤ weight height F n x) →
      (S.card : ℝ) ≤ C * H ^ ε * (1 + H ^ j / Y) := by
  obtain ⟨C, hc, hcount⟩ := hd.ball g ε he
  refine ⟨C * (2 : ℝ) ^ ε * (2 : ℝ) ^ j, by positivity, fun H Y hH hY S hs => ?_⟩
  have hH₀ : 0 < H := by linarith
  have hY₀ : 0 < Y := by linarith
  have h₂ : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h := hcount (2 * H) Y (by linarith) hY₀ S (fun x hx =>
    ⟨(hs x hx).2.1.le, (hs x hx).2.2⟩)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hH₀.le, mul_pow] at h
  calc
    _ ≤ C * (2 ^ ε * H ^ ε) * (2 ^ j + 2 ^ j * H ^ j / Y) :=
      h.trans (mul_le_mul_of_nonneg_left (add_le_add_left h₂ _) (by positivity))
    _ = _ := by ring

/-- Finiteness does not require a Northcott hypothesis once the
uniform counting estimate is available. -/
theorem Density.bounded_finite (hd : Density height F n j) (g : Growth height F n)
    (H : ℝ) (hH : 1 ≤ H) : {x | height x ≤ H}.Finite := by
  obtain ⟨C, _, hc⟩ := hd 1 zero_lt_one
  have ht := log_nonneg hH
  have hn := g.nonneg
  apply finite_of_card_bound (B := C * exp ((j * log H + g.cost) + 1 * log H))
  intro S hs
  refine hc _ _ ht (by positivity) S (fun x hx => ?_)
  have hh := log_le_log (g.height_pos x) (show height x ≤ H from hs x hx)
  exact ⟨hh, (g.score_le _).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hh (by positivity)) _)⟩

namespace Density

variable {kernel m : A → ℕ}

/-- The canonical finite box at the numerical height cutoff. -/
def heightBox (hd : Density height F n j) (g : Growth height F n) (T : ℝ) : Finset A :=
  if hT : 1 ≤ T then
    (hd.bounded_finite g (T ^ (1 + 1/400 : ℝ)) (one_le_rpow hT (by norm_num))).toFinset
  else ∅

theorem mem_heightBox (hd : Density height F n j) (g : Growth height F n)
    (T : ℝ) (hT : 1 ≤ T) (x : A) :
    x ∈ hd.heightBox g T ↔ height x ≤ T ^ (1 + 1/400 : ℝ) := by
  simp [heightBox, hT]

/-- A height cutoff is unnecessary for finiteness of the kernel count
once the degree is strictly larger than twice the argument dimension. -/
theorem kernel_finite (hd : Density height F n j) (hp : Pointwise height F n j)
    (g : Growth height F n) (hf : ∀ x, F x = kernel x * m x ^ 2)
    (hj : 0 < j) (hn : 2 * j < n) (P : A → Prop) (T : ℝ) (hT : 1 ≤ T) :
    {x | (kernel x : ℝ) ≤ T ^ (n : ℝ) ∧ P x}.Finite := by
  have h₁ := hd.bounded_finite g (T ^ (1 + 1/400 : ℝ)) (one_le_rpow hT (by norm_num))
  have h₂ := (hd.high_tail hp g hf hj hn (by norm_num : (0 : ℝ) < 1/400)).finite T hT
  apply (h₁.union h₂).subset
  intro x hx
  rcases le_or_gt (height x) (T ^ (1 + 1/400 : ℝ)) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hx.1⟩

/-- A finite kernel count with any prescribed extra test, such as a
fixed congruence condition on the signed kernel. -/
def kernelBox (hd : Density height F n j) (hp : Pointwise height F n j)
    (g : Growth height F n) (hf : ∀ x, F x = kernel x * m x ^ 2)
    (hj : 0 < j) (hn : 2 * j < n) (P : A → Prop) (T : ℝ) : Finset A :=
  if hT : 1 ≤ T then (hd.kernel_finite hp g hf hj hn P T hT).toFinset else ∅

theorem mem_kernelBox (hd : Density height F n j) (hp : Pointwise height F n j)
    (g : Growth height F n) (hf : ∀ x, F x = kernel x * m x ^ 2)
    (hj : 0 < j) (hn : 2 * j < n) (P : A → Prop) (T : ℝ) (hT : 1 ≤ T) (x : A) :
    x ∈ hd.kernelBox hp g hf hj hn P T ↔ (kernel x : ℝ) ≤ T ^ (n : ℝ) ∧ P x := by
  simp [kernelBox, hT]

end Density

end BeyondBox.RadicalBound
