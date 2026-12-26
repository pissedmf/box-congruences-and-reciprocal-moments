module

public import BeyondBox.Polarization.Uniform
public import BeyondBox.Slope.Descent

/-!
# Determinant classes on the common system of models

The twist is the nef class obtained from the determinant of a quotient.
The effective difference uses saturation of the sum. The descent and
boundedness of degrees are deductions.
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

structure Bundle (P : Models V) (G : Set (F ≃+* F)) (I : Type*) [Fintype I] where
  det : Space F I → V
  twist : ∀ U : Space F I, (finrank F U:ℝ) • P.H - det U ∈ P.nef
  saturated : ∀ U W, (det (U ⊔ W) + det (U ⊓ W)) - (det U + det W) ∈ P.effective

namespace Bundle

variable (E : Bundle P G I)

def Invariant (a : V →ₗ[ℝ] ℝ) :=
  ∀ σ ∈ G, ∀ U, a (E.det (conjugate σ U)) = a (E.det U)

def Test (a : V →ₗ[ℝ] ℝ) :=
  ∀ U, Defined G U → a (E.det U) ≤ 0

theorem laws (ha : P.Positive a) (hi : E.Invariant a) : Laws G (a ∘ E.det) := by
  refine ⟨fun U W => ?_,hi,⟨Fintype.card I * a P.H,fun U => ?_⟩⟩
  · have h := ha _ (E.saturated U W)
    rw [map_sub,map_add,map_add] at h
    exact sub_nonneg.mp h
  have h := ha _ (P.included (E.twist U))
  rw [map_sub,map_smul,smul_eq_mul] at h
  refine (sub_nonneg.mp h).trans (mul_le_mul_of_nonneg_right ?_ (ha _ (P.included P.ample)))
  exact Nat.cast_le.mpr (by simpa using U.finrank_le)

theorem degree (ha : P.Positive a) (hi : E.Invariant a) (hf : E.Test a)
    (U : Space F I) : a (E.det U) ≤ 0 :=
  nonpositive (E.laws ha hi) hf U

end Bundle

def error (P : Models V) (a : V →ₗ[ℝ] ℝ) (τ ε : ℝ) :=
  τ * P.Δ P.H + ε * (P.perturbed a τ P.H + a P.H)

theorem error_nonneg (ha : P.Positive a) (ht : 0 < τ) (he : 0 < ε) :
    0 ≤ error P a τ ε :=
  add_nonneg (mul_nonneg ht.le (P.nonneg _ (P.included P.ample)))
    (mul_nonneg he.le (add_nonneg (P.adjusted ha ht _ (P.included P.ample))
      (ha _ (P.included P.ample))))

theorem Bundle.slope (E : Bundle P G I) (ha : P.Positive a) (hi : E.Invariant a)
    (hf : E.Test a) (ht : 0 < τ) (he : ε < 1) (hc : P.Close (P.perturbed a τ) A ε)
    (U : Space F I) :
    P.mass (P.perturbed a τ) * P.power A (E.det U) ≤ (finrank F U:ℝ) * error P a τ ε := by
  let X := (finrank F U:ℝ) • P.H - E.det U
  have hl : (finrank F U:ℝ) * a P.H ≤ a X := by
    rw [show a X = (finrank F U:ℝ) * a P.H - a (E.det U) by simp [X]]
    linarith only [E.degree ha hi hf U]
  have h₂ : a X ≤ P.perturbed a τ X :=
    le_add_of_nonneg_right (mul_nonneg ht.le (P.nonneg X (P.included (E.twist U))))
  have h₃ := (mul_le_mul_of_nonneg_left (hl.trans h₂)
    (sub_nonneg.mpr he.le)).trans (hc X (E.twist U)).1
  have h₄ := mul_le_mul_of_nonneg_left (hc P.H P.ample).2 (Nat.cast_nonneg (α := ℝ) (finrank F U))
  unfold error
  simp only [X,map_sub,map_smul,smul_eq_mul,Models.perturbed,LinearMap.add_apply,
    LinearMap.smul_apply] at h₃ h₄ ⊢
  linarith only [h₃,h₄]

end BeyondBox.Polarization
