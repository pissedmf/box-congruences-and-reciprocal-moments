module

public import BeyondBox.Polarization.Variation

/-!
# Relative approximation with an arbitrarily small common error
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module
open scoped Classical

namespace BeyondBox.Polarization

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {a : V →ₗ[ℝ] ℝ} {τ ε x : ℝ} {A B : V}

namespace Models

variable (P : Models V)

theorem invert {s b : ℝ} (hs : 0 ≤ s) (he : 0 < ε) (he' : ε < 1)
    (hl : (1-ε/2)*s ≤ b) (hu : b ≤ (1+ε/2)*s) :
    (1-ε)*b ≤ s ∧ s ≤ (1+ε)*b := by
  constructor
  · refine (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr he'.le)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hs (by nlinarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1+ε))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left hs (by nlinarith)

def Close (a : V →ₗ[ℝ] ℝ) (A : V) (ε : ℝ) :=
  ∀ B ∈ P.nef, (1-ε)*a B ≤ P.mass a * P.power A B ∧
    P.mass a * P.power A B ≤ (1+ε)*a B

theorem simultaneous (ha : P.Positive a) (hm : 0 < P.mass a) (he : 0 < ε) (he' : ε < 1) :
    ∃ A ∈ P.normalized, P.Close a A ε := by
  obtain ⟨u,hu,hu',hu₁,hu₂⟩ := step P.dim (show 0 < ε/4 by positivity)
  obtain ⟨A,hA,hA'⟩ := P.approach hm (show 0 < ε/4*u by positivity)
  refine ⟨A,hA,fun B hB => ?_⟩
  have hs := P.mixed A hA B hB
  rcases hs.eq_or_lt with hz | hp
  · simp [hz.symm,P.vanishing ha hm hA hB hz.symm]
  obtain ⟨h₁,h₂⟩ := P.both ha hm hA hB hp hu hu'
  have h₃ := (mul_le_mul_of_nonneg_left hu₁ hm.le).trans h₁
  have h₄ := (mul_le_mul_of_nonneg_left hu₂ hm.le).trans h₂
  have h₅ : P.mass a * ((1-ε/2)*u) ≤ (u/P.power A B)*a B := by
    linarith only [hA',h₃]
  have h₆ : (u/P.power A B)*a B ≤ P.mass a * ((1+ε/2)*u) := by
    linarith only [hA',h₄]
  rw [div_mul_eq_mul_div,le_div_iff₀ hp] at h₅
  rw [div_mul_eq_mul_div,div_le_iff₀ hp] at h₆
  apply invert (mul_nonneg hm.le hp.le) he he' <;> apply le_of_mul_le_mul_left _ hu
  · linarith only [h₅]
  linarith only [h₆]

end Models

end BeyondBox.Polarization
