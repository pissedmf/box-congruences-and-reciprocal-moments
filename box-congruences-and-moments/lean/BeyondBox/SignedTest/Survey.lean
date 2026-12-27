module

public import BeyondBox.SignedTest.Notation
public import BeyondBox.SignedTest.Fractions

/-!
# Signed test on the actual set of numerator-denominator pairs
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest


open Filter MultiplierMoment

def average (U L ε : ℝ) (M N K q : ℕ) (a σ : ℤ) : ℝ :=
  let G := nearby U L q a σ
  (∑ x ∈ G, P x.2 x.1 M N (target σ ε K q x.2)) / G.card

/-- The normalized estimate with exactly the exponents in the statement.
In particular the multiplier in the summand is the numerator itself. -/
def Survey (bound : ℤ → ℝ → ℝ) : Prop :=
  ∀ (b C ε c : ℝ), Parameters b C ε c → ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
    ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, ∀ (M K q : ℕ) (a : ℤ),
      (N:ℝ)/C ≤ M → (M:ℝ) ≤ C*N → (q:ℝ) ≤ (N:ℝ)^(2-2*b) →
      (N:ℝ)^(10*b) ≤ K → (N:ℝ)^(1-b/2) < (q:ℝ)/K →
      0 < q → IsCoprime a (q:ℤ) →
      bound σ (average ((N:ℝ)^(2-b)) (c*K*(N:ℝ)^(-b)) ε M N K q a σ) ≤ e

variable {b C ε c : ℝ} {σ a : ℤ} {M N K q : ℕ}

theorem average_eq (hp : Parameters b C ε c) (hs : Room N C (radius N b) ε c)
    (hd : Scale N M K q a C (radius N b)) (hx : Hard N K q (radius N b)) :
    average ((N:ℝ)^(2-b)) (c*K*(N:ℝ)^(-b)) ε M N K q a σ =
      (∑ p ∈ testSet (radius N b) c N K q a σ, primitiveValue ε M N K q a σ p) /
        (testSet (radius N b) c N K q a σ).card := by
  have hr : 0 < radius N b := by linarith [hs.radius]
  have hN : 0 < N := Nat.cast_pos.mp (hr.trans_le hs.size)
  have hU : 0 ≤ outer N (radius N b) := by unfold outer; positivity
  have hL := hd.narrow hp hs hx
  simp only [average,← outer_eq hN,← width_eq,nearby_sum hU hL,nearby_card hU hL,
    fraction,testSet,primitiveValue]

theorem survey_iff_mean (bound : ℤ → ℝ → ℝ) : Survey bound ↔ MeanTest bound := by
  constructor
  · intro h b C ε c hp σ hσ e he
    filter_upwards [h b C ε c hp σ hσ e he,hp.eventual] with N hN hs
    intro M K q a hd hx
    have hr : 0 < radius N b := by linarith [hs.radius]
    have hN' : 0 < N := Nat.cast_pos.mp (hr.trans_le hs.size)
    obtain ⟨h₁,h₂,h₃,h₄,hq,ha⟩ := (scale_iff hN').mp hd
    have hx' := (hard_iff hN' (hd.Kpos hr)).mp hx
    have ht := hN M K q a h₁ h₂ h₃ h₄ hx' hq ha
    rw [average_eq hp hs hd hx] at ht
    exact ht
  · intro h b C ε c hp σ hσ e he
    filter_upwards [h b C ε c hp σ hσ e he,hp.eventual] with N hN hs
    intro M K q a h₁ h₂ h₃ h₄ hx' hq ha
    have hr : 0 < radius N b := by linarith [hs.radius]
    have hN' : 0 < N := Nat.cast_pos.mp (hr.trans_le hs.size)
    have hd : Scale N M K q a C (radius N b) :=
      (scale_iff hN').mpr ⟨h₁,h₂,h₃,h₄,hq,ha⟩
    have hx := (hard_iff hN' (hd.Kpos hr)).mpr hx'
    rw [average_eq hp hs hd hx]
    exact hN M K q a hd hx

end BeyondBox.SignedTest
