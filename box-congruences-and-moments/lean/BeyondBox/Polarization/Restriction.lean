module

public import BeyondBox.Polarization.Choice
public import BeyondBox.Contact.Curve

/-!
# From restriction data to a negative test curve

The positive scale z is allowed to vary with the chosen model and curve.
The hypothesis on the top slope is the numerical consequence of
Mehta–Ramanathan applied to the Harder–Narasimhan factors.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module
open scoped Classical

namespace BeyondBox.Polarization

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {a : V →ₗ[ℝ] ℝ} {τ ε x : ℝ} {A B : V}

open Slope

variable {F I : Type*} [Field F] [Fintype I] {G : Set (F ≃+* F)} {P : Models V}

open Contact

variable {J : Type*} [Fintype J] {n : J → ℕ} {r : ℕ} {μ : J → ℝ} {z : ℝ}
  {E : ∀ j, Bundle P G (Fin (n j))}

def Realizes (E : ∀ j, Bundle P G (Fin (n j))) (A : V) (z : ℝ) (μ : J → ℝ) :=
  ∀ j, μ j ≤ 0 ∨ ∃ U : Space F (Fin (n j)), 0 < finrank F U ∧
    (finrank F U:ℝ) * μ j ≤ z * P.power A ((E j).det U)

omit [Fintype J] in
theorem realized (h : Realizes E A z μ) (hz : 0 < z) (ha : P.Positive a)
    (hi : ∀ j, (E j).Invariant a) (hf : ∀ j, (E j).Test a) (ht : 0 < τ) (he : 0 < ε)
    (he' : ε < 1) (hc : P.Close (P.perturbed a τ) A ε) (j : J) :
    P.mass (P.perturbed a τ) * max 0 (μ j) ≤ z * error P a τ ε := by
  rw [mul_max_of_nonneg _ _ (P.positive_mass ha ht).le,mul_zero]
  refine max_le (mul_nonneg hz.le (error_nonneg ha ht he)) ?_
  obtain hu | ⟨U,hU,hU'⟩ := h j
  · exact (mul_nonpos_of_nonneg_of_nonpos (P.positive_mass ha ht).le hu).trans
      (mul_nonneg hz.le (error_nonneg ha ht he))
  have hx := (E j).slope ha (hi j) (hf j) ht he' hc U
  have h₀ := mul_le_mul_of_nonneg_left hU' (P.positive_mass ha ht).le
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hU : 0 < (finrank F U:ℝ))
  linarith only [h₀,mul_le_mul_of_nonneg_left hx hz.le]

theorem total {m e : ℝ} (h : ∀ j, m * max 0 (μ j) ≤ e) :
    m * cost r n μ ≤ ((r:ℝ) * ∑ j, (n j:ℝ)) * e := by
  rw [cost,mul_left_comm,Finset.mul_sum _ _ m, mul_assoc (r:ℝ) _ e,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h j) (Nat.cast_nonneg _)

theorem negative (ha : P.Positive a) {L : V} (hn : a L < 0)
    (hl : ∃ X ∈ P.nef, ∃ Y ∈ P.nef, L = X-Y)
    (hi : ∀ j, (E j).Invariant a) (hf : ∀ j, (E j).Test a) (r : ℕ) :
    ∃ A ∈ P.normalized, ∀ z : ℝ, 0 < z → ∀ μ, Realizes E A z μ →
      z * P.power A L + cost r n μ < 0 := by
  obtain ⟨t,e,ht,he,he',Z,hz,h,hz'⟩ := choice ha hn hl ((r:ℝ) * ∑ j, (n j:ℝ))
  refine ⟨Z,hz,fun z hz μ hm => ?_⟩
  have h₁ := total (r := r) (n := n) (realized hm hz ha hi hf ht he he' h)
  have h₂ := mul_neg_of_pos_of_neg hz hz'
  apply neg_of_mul_neg_right _ (P.positive_mass ha ht).le
  linarith only [h₁,h₂]

end BeyondBox.Polarization
