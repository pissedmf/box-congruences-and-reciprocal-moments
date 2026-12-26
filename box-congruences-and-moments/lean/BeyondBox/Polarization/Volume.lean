module

public import BeyondBox.Polarization.Root

/-!
# Volume estimates on the system of higher models

V is the direct limit of numerical classes under birational pullback.
The scale of the complete intersections is fixed by A^N = 1. The model
inputs are the usual nef intersection rules, the Hodge lower bound,
the algebraic Morse inequality and Fujita approximation.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module
open scoped Classical

namespace BeyondBox.Polarization

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {a : V →ₗ[ℝ] ℝ} {τ ε x : ℝ} {A B : V}

structure Models (V : Type*) [AddCommGroup V] [Module ℝ V] where
  N : ℝ
  dim : 0 < N
  normalized : Set V
  existsA : normalized.Nonempty
  effective : Set V
  nef : Set V
  ample_nef : normalized ⊆ nef
  included : nef ⊆ effective
  vol : V → ℝ
  power : V → V →ₗ[ℝ] ℝ
  mixed : ∀ A ∈ normalized, ∀ B ∈ nef, 0 ≤ power A B
  binomial : ∀ A ∈ normalized, ∀ B ∈ nef, ∀ t : ℝ, 0 ≤ t →
    1 + N*t*power A B ≤ vol (A + t • B)
  morse : ∀ A ∈ normalized, ∀ B ∈ nef, ∀ t : ℝ, 0 ≤ t →
    1 - N*t*power A B ≤ vol (A - t • B)
  fujita : ∀ X, 0 < vol X → ∀ t, 0 < t → t < (vol X)^(1/N) →
    ∃ A ∈ normalized, X - t • A ∈ effective
  H : V
  ample : H ∈ nef
  Δ : V →ₗ[ℝ] ℝ
  nonneg : ∀ X ∈ effective, 0 ≤ Δ X
  hodge : ∃ c : ℝ, 0 < c ∧ ∀ A ∈ normalized, c ≤ Δ A

namespace Models

variable (P : Models V)

def Positive (a : V →ₗ[ℝ] ℝ) := ∀ X ∈ P.effective, 0 ≤ a X
def perturbed (a : V →ₗ[ℝ] ℝ) (τ : ℝ) := a + τ • P.Δ
def mass (a : V →ₗ[ℝ] ℝ) := sInf (a '' P.normalized)

theorem adjusted (ha : P.Positive a) (ht : 0 < τ) : P.Positive (P.perturbed a τ) := by
  intro X hx
  exact add_nonneg (ha X hx) (mul_nonneg ht.le (P.nonneg X hx))

theorem positive_mass (ha : P.Positive a) (ht : 0 < τ) : 0 < P.mass (P.perturbed a τ) := by
  obtain ⟨c,hc,h⟩ := P.hodge
  refine lt_of_lt_of_le (mul_pos ht hc) (le_csInf (P.existsA.image _) ?_)
  rintro _ ⟨Y,hy,rfl⟩
  exact le_add_of_nonneg_of_le (ha Y (P.included (P.ample_nef hy)))
    (mul_le_mul_of_nonneg_left (h Y hy) ht.le)

theorem minimal (ha : P.Positive a) (hA : A ∈ P.normalized) : P.mass a ≤ a A := by
  apply csInf_le _ (mem_image_of_mem _ hA)
  refine ⟨0,?_⟩
  rintro _ ⟨X,hX,rfl⟩
  exact ha X (P.included (P.ample_nef hX))

theorem approach (hm : 0 < P.mass a) (he : 0 < ε) :
    ∃ A ∈ P.normalized, a A ≤ P.mass a * (1+ε) := by
  have h : P.mass a < P.mass a * (1+ε) := by nlinarith
  obtain ⟨_,⟨Y,hY,rfl⟩,hy⟩ := exists_lt_of_csInf_lt (P.existsA.image a) h
  exact ⟨Y,hY,hy.le⟩

theorem lower (ha : P.Positive a) (hm : 0 < P.mass a) (X : V) (hX : 0 < P.vol X) :
    P.mass a * (P.vol X)^(1/P.N) ≤ a X := by
  by_contra! h
  have hlt : max 0 (a X/P.mass a) < (P.vol X)^(1/P.N) :=
    max_lt (by positivity) ((div_lt_iff₀ hm).mpr (by rwa [mul_comm]))
  obtain ⟨t,ht,hu⟩ := exists_between hlt
  obtain ⟨ht',ht''⟩ := max_lt_iff.mp ht
  obtain ⟨Y,hY,hy⟩ := P.fujita X hX t ht' hu
  have hb := ha _ hy
  rw [map_sub,map_smul,smul_eq_mul] at hb
  exact ((div_lt_iff₀ hm).mp ht'').not_ge
    ((mul_le_mul_of_nonneg_left (P.minimal ha hY) ht'.le).trans (sub_nonneg.mp hb))

end Models

end BeyondBox.Polarization
