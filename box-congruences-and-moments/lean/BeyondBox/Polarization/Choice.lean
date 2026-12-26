module

public import BeyondBox.Polarization.Bundle

/-!
# A single choice for the main class and all slopes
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

theorem small (u v : ℝ) (hu : u < 0) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ u + t*v < 0 := by
  obtain ⟨t,ht,h⟩ := exists_pos_mul_lt (neg_pos.mpr hu) (|v| + (-u))
  have ht' : t < 1 := by
    apply lt_of_mul_lt_mul_left _ (neg_nonneg.mpr hu.le)
    rw [mul_one]
    nlinarith only [h,mul_nonneg (abs_nonneg v) ht.le]
  exact ⟨t,ht,ht',by nlinarith only [h,mul_neg_of_pos_of_neg ht hu,
    mul_le_mul_of_nonneg_right (le_abs_self v) ht.le]⟩

theorem main_class {X Y : V} (hx : X ∈ P.nef) (hy : Y ∈ P.nef)
    (h : P.Close a A ε) :
    P.mass a * P.power A (X-Y) ≤ a (X-Y) + ε*(a X + a Y) := by
  rw [map_sub,map_sub]
  linarith only [(h _ hx).2,(h _ hy).1]

/-- Simultaneity includes the determinant of a subspace selected only
after the polarization is chosen. -/
theorem choice (ha : P.Positive a) {L : V} (hn : a L < 0)
    (hl : ∃ X ∈ P.nef, ∃ Y ∈ P.nef, L = X-Y) (w : ℝ) :
    ∃ τ ε : ℝ, 0 < τ ∧ 0 < ε ∧ ε < 1 ∧ ∃ A ∈ P.normalized,
      P.Close (P.perturbed a τ) A ε ∧
      P.mass (P.perturbed a τ) * P.power A L + w * error P a τ ε < 0 := by
  obtain ⟨X,hx,Y,hy,rfl⟩ := hl
  obtain ⟨u,hu,_,hu'⟩ := small (a (X-Y)) (P.Δ (X-Y) + w*P.Δ P.H) hn
  let c := P.perturbed a u
  have hn' : c (X-Y) + w*u*P.Δ P.H < 0 := by
    change a (X-Y) + u*P.Δ (X-Y) + w*u*P.Δ P.H < 0
    linarith only [hu']
  obtain ⟨t,ht,ht',ht''⟩ := small _ (c X + c Y + w * (c P.H + a P.H)) hn'
  obtain ⟨Z,hz,h⟩ := P.simultaneous (P.adjusted ha hu) (P.positive_mass ha hu) ht ht'
  refine ⟨u,t,hu,ht,ht',Z,hz,h,?_⟩
  unfold error
  change P.mass c * P.power Z (X - Y) + w * (u * P.Δ P.H + t * (c P.H + a P.H)) < 0
  have hm := main_class (a := c) hx hy h
  linarith only [hm,ht'']

end BeyondBox.Polarization
