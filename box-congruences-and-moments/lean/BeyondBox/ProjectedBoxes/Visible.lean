module

public import BeyondBox.ProjectedBoxes.Scale
public import BeyondBox.ProjectedBoxes.Estimate

/-!
# Visible modular hyperbolas in two translated intervals
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProjectedBoxes

open Real

private theorem numerical {x s e t r z C A δ : ℝ}
    (hx : 1 ≤ x) (hs : 1 ≤ s) (he : 1 ≤ e)
    (ht : t ≤ x) (hr : r ≤ 2*s) (hz : z ≤ 2*(x*s))
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hδ : 0 < δ) :
    t * (C * e * s + 2) + z +
      A * e^3 * (2 * r + z) +
      4 * r * (6/δ * e) * (A * e^3 * 16) ≤
      (C + 4 + 6*A + 768*A/δ) * (x*s*e^4) := by
  have hx' := zero_le_one.trans hx
  have hs' := zero_le_one.trans hs
  have he' := zero_le_one.trans he
  have h1 : 1 ≤ e^4 := one_le_pow₀ he
  have h2 : e ≤ e^4 := le_self_pow₀ he (by decide)
  have h3 : e^3 ≤ e^4 := pow_le_pow_right₀ he (by decide)
  have hu : s ≤ x*s := le_mul_of_one_le_left hs' hx
  have hv : x*s ≤ x*s*e^4 := le_mul_of_one_le_right (by positivity) h1
  have hw : x ≤ x*s*e^4 := (le_mul_of_one_le_right hx' hs).trans hv
  have H₁ : t * (C * e * s + 2) ≤ (C+2) * (x*s*e^4) := by
    apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ C*e*s+2)).trans
    have H := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ x*C*s)
    linarith
  have H₂ : A * e^3 * (2 * r + z) ≤ 6*A * (x*s*e^4) := by
    calc
      _ ≤ A * e^3 * (6 * (x*s)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ A * e^4 * (6 * (x*s)) := by gcongr
      _ = _ := by ring
  have H₃ : 4*r*(6/δ*e)*(A*e^3*16) ≤ 768*A/δ * (x*s*e^4) := by
    have : r ≤ 2*(x*s) := by linarith
    calc
      _ ≤ 4*(2*(x*s))*(6/δ*e)*(A*e^3*16) := by gcongr
      _ = _ := by ring
  linarith

theorem visible_estimate {C A δ : ℝ} (hc : Completion δ C) (hC : 0 ≤ C)
    (hb : Boxes δ A) (hA : 0 ≤ A) (hδ : 0 < δ)
    {q : ℕ} (hq : 1 < q) {a : ZMod q} (ha : IsUnit a) {I J : Band}
    (hI : I.top ≤ q) (hJ : J.top ≤ q) (hv : (q:ℝ)^(3/2:ℝ) ≤ area I J) :
    |(visible a I J : ℝ) - mainTerm q I J| ≤
      (C + 4 + 6*A + 768*A/δ) * errorScale q I J (4*δ) := by
  have H := balance hq hI hJ hv
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq.le
  have h₃ : (q:ℝ)^(3*δ) = ((q:ℝ)^δ)^3 := by
    rw [mul_comm, ← Real.rpow_mul_natCast (Nat.cast_nonneg q)]
    norm_num
  have h₄ : (q:ℝ)^(4*δ) = ((q:ℝ)^δ)^4 := by
    rw [mul_comm, ← Real.rpow_mul_natCast (Nat.cast_nonneg q)]
    norm_num
  apply (three_ranges hc hC hb hA hδ hq ha hI hJ H.pos H.tr H.rq H.large H.covers).trans
  rw [← scale_identity hq, h₄, h₃]
  exact numerical H.one (Real.one_le_sqrt.mpr hq') (Real.one_le_rpow hq' hδ.le)
    H.lower H.upper H.tail hC hA hδ

/-- The two input estimates are made uniform in the modulus and translations.
The implied constant here is independent of the residue, modulus and box. -/
theorem visible_asymptotic
    (completion : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ Completion δ C)
    (boxes : ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 ≤ A ∧ Boxes δ A)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ q : ℕ, 1 < q → ∀ a : ZMod q, IsUnit a →
      ∀ I J : Band, I.top ≤ q → J.top ≤ q → (q:ℝ)^(3/2:ℝ) ≤ area I J →
        |(visible a I J : ℝ) - 6 * area I J / (π^2 * q) *
          ∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ))⁻¹| ≤
        K * (√(area I J) * (q:ℝ)^(-(1/4:ℝ) + ε)) := by
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨C,hC,hc⟩ := completion _ hδ
  obtain ⟨A,hA,hb⟩ := boxes _ hδ
  refine ⟨C+4+6*A+768*A/(ε/4), by positivity, fun q hq a ha I J hI hJ hv => ?_⟩
  have h := visible_estimate hc hC hb hA hδ hq ha hI hJ hv
  rw [show 4 * (ε/4) = ε by ring] at h
  exact h

end BeyondBox.ProjectedBoxes
