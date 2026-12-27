module

public import BeyondBox.SphereBands.Cover
public import BeyondBox.SphereCaps.Round

/-!
# Counting the pieces on three-dimensional spheres
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.SphereCaps
open scoped Classical

namespace BeyondBox.SphereBands

variable {M : ℕ} {m : Measurement 3 M} {S : Set (Fin M → ℝ)}
  {R H δ ε C : ℝ}

/-- A rational level can be chosen from the first site. It need not come
from an integral radius. -/
theorem curve_estimate (hc : ComplexCurveBound) (D : ℕ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (A : Finset (Fin 3 → ℤ)),
      1 ≤ R → (∀ x ∈ A, OnSphere R x) → HasEquation A (level ((R : ℂ)^2)) D →
      (A.card : ℝ) ≤ C * R^δ := by
  obtain ⟨C, hC, h⟩ := hc D δ hδ
  refine ⟨C * (2:ℝ)^δ, by positivity, ?_⟩
  intro R A hR hA hg
  have hR' : 0 < R := by linarith
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [card_empty, Nat.cast_zero]
    positivity
  let u := ∑ j, (x j : ℚ)^2
  have hu : (u : ℝ) = R^2 := by
    unfold u
    push_cast
    exact hA x hx
  have hp : 0 < u := by
    have h' : 0 < (u : ℝ) := by rw [hu]; positivity
    exact_mod_cast h'
  obtain ⟨G, hd, ⟨z, hz, hn⟩, he⟩ := hg
  have hu' : (u : ℂ) = (R : ℂ)^2 := by
    simpa using congrArg Complex.ofReal hu
  apply le_trans (h u R 0 G A hp hR'.le hd ⟨z, by rw [hu']; exact hz, hn⟩ ?_)
  · rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR'.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith) hδ.le) hC.le
  intro y hy
  refine ⟨?_, fun i => by simpa using coord_bound (hA y hy) hR'.le i, he y hy⟩
  apply Rat.cast_injective (α := ℝ)
  rw [hu]
  push_cast
  exact hA y hy

private theorem absorb (hR : 1 ≤ R) (hH : 0 ≤ H) (hδ : 0 ≤ δ) (hd : δ + δ ≤ ε)
    (hC : 0 ≤ C) {n : ℕ} (hn : (n : ℝ) ≤ 2*H*R^δ + 1) :
    (n : ℝ) * (C * R^δ) ≤ (2*C) * (1+H) * R^ε := by
  have hR' : 0 < R := by linarith
  have h1 := Real.one_le_rpow hR hδ
  have h2 := Real.rpow_le_rpow_of_exponent_le hR hd
  rw [Real.rpow_add hR'] at h2
  calc
    _ ≤ (2 * (1+H) * R^δ) * (C * R^δ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (2*C)*(1+H) * (R^δ * R^δ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The argument also applies to a normalized polynomial measurement. -/
theorem full_measurement (hc : ComplexCurveBound) (hs : NarrowSupport m (single S)) :
    FullMeasurement 3 M m S := by
  intro ε hε
  let δ := min (ε/3) (1/3)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have he : δ + δ ≤ ε := by
    have h : δ ≤ ε/3 := min_le_left _ _
    linarith
  obtain ⟨D, r, _, h⟩ := hs.cover hδ hd
  obtain ⟨C, hC, hcurve⟩ := curve_estimate hc D hδ
  let K := 2*C + (cube 3 r).card
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K, hk, ?_⟩
  intro R H a v A hR hH hv hA
  have h1 : 1 ≤ R := by linarith
  have h0 : 0 ≤ R := by linarith
  by_cases hRr : r ≤ R
  · obtain ⟨n, P, hn, hP, hg⟩ := h R hRr H hH (fun _ => v) hv (fun _ => a) A
      (fun x hx => ⟨(hA x hx).1, fun _ => (hA x hx).2⟩)
    have hb (b : Fin 1 → Fin n) (_ : b ∈ univ) : ((P b).card : ℝ) ≤ C*R^δ :=
      hcurve R (P b) h1 (fun x hx => (hA x ((hg b).1 hx)).1) (hg b).2.1
    have hall := cover_estimate hP hb
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_one] at hall
    apply (hall.trans (absorb h1 hH hδ.le he hC.le hn)).trans
    have hk' : 2*C ≤ K := le_add_of_nonneg_right (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk' (by positivity)) (by positivity)
  have hsm := small_radius h0 (le_of_not_ge hRr)
    (A := A) (fun x hx => (hA x hx).1)
  refine hsm.trans (le_trans (show ((cube 3 r).card : ℝ) ≤ K by
    unfold K; linarith) ?_)
  exact (le_mul_of_one_le_right hk.le (show 1 ≤ 1+H by linarith)).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h1 hε.le))

theorem full_of_height {T : Set (Normals 1 M)} (hc : ComplexCurveBound)
    (hm : BoundedMeasurement m) (hS : Margin (single S) T) (h : HeightComparison m T) :
    FullMeasurement 3 M m S := full_measurement hc (narrow_support le_rfl hm hS h)

end BeyondBox.SphereBands
