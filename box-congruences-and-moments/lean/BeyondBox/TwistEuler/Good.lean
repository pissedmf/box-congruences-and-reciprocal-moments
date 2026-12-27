module

public import BeyondBox.TwistEuler.Weights
public import BeyondBox.TwistEuler.Elementary

/-!
# Logarithmic main term at an unramified prime
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistEuler

open Real

variable {n : ℕ} {r : ℕ → Fin (n+1) → ℕ} {R : ℕ → ℕ → ℕ} {S : Finset ℕ} {p : ℕ}

def alpha (r : ℕ → Fin (n+1) → ℕ) (p : ℕ) (s : Fin (n+1) → ℝ) :=
  ∑ i, (r p i:ℝ) * x p (s i)

def beta (r : ℕ → Fin (n+1) → ℕ) (p : ℕ) (s : Fin (n+1) → ℝ) :=
  ∑ i, (r p i:ℝ) * (x p (s i) / (1 - x p (s i)))

theorem continuous_beta (r : ℕ → Fin (n+1) → ℕ) (hp : p.Prime) : Continuous (beta r p) := by
  unfold beta
  refine continuous_finsetSum _ fun i _ => ?_
  have hc : Continuous (fun s : Fin (n+1) → ℝ => x p (s i)) :=
    (continuous_x p).comp (continuous_apply i)
  exact continuous_const.mul (hc.div (continuous_const.sub hc)
    (fun s => (sub_pos.mpr (x_lt_one hp (s i))).ne'))

private theorem geom_bounds (hp : p.Prime) (t : ℝ) :
    0 ≤ x p t / (1 - x p t) ∧ x p t / (1 - x p t) ≤ 2 * (p:ℝ)⁻¹ ∧
    0 ≤ x p t / (1 - x p t) - x p t ∧
    x p t / (1 - x p t) - x p t ≤ 2 * ((p:ℝ)⁻¹)^2 := by
  have h0 := x_nonneg p t
  have h1 := x_le_half hp t
  have h2 := x_le hp t
  have h3 := sub_pos.mpr (x_lt_one hp t)
  have h4 : x p t / (1 - x p t) ≤ 2 * x p t := by
    rw [div_le_iff₀ h3]
    nlinarith
  have he : x p t / (1 - x p t) - x p t = x p t * (x p t / (1-x p t)) := by
    field_simp
    ring
  rw [he]
  have h5 : 0 ≤ x p t / (1-x p t) := by positivity
  exact ⟨h5, by linarith, mul_nonneg h0 h5, by nlinarith [mul_le_mul_of_nonneg_left h4 h0]⟩

namespace Bounds

variable (h : Bounds r R S)
include h

theorem beta_bounds (hp : p.Prime) (hs : p ∉ S) (s : Fin (n+1) → ℝ) :
    0 ≤ beta r p s ∧ beta r p s ≤ 8 * (p:ℝ)⁻¹ ∧
    0 ≤ beta r p s - alpha r p s ∧ beta r p s - alpha r p s ≤ 8 * ((p:ℝ)⁻¹)^2 := by
  have aux (f : Fin (n+1) → ℝ) {u : ℝ} (hu : 0 ≤ u)
      (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 2*u) :
      0 ≤ ∑ i, (r p i:ℝ) * f i ∧ ∑ i, (r p i:ℝ) * f i ≤ 8 * u := by
    refine ⟨sum_nonneg fun i _ => mul_nonneg (by positivity) (hf i).1, ?_⟩
    calc
      _ ≤ ∑ i, (r p i:ℝ) * (2*u) := sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hf i).2 (by positivity)
      _ ≤ 8 * u := by
            rw [← sum_mul]
            nlinarith [mul_le_mul_of_nonneg_right (h.good_total hp hs) hu]
  have hβ := aux (fun i => x p (s i) / (1 - x p (s i))) (u := (p:ℝ)⁻¹) (by positivity)
    (fun i => ⟨(geom_bounds hp _).1, (geom_bounds hp _).2.1⟩)
  refine ⟨hβ.1,hβ.2,?_⟩
  unfold beta alpha
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  exact aux _ (by positivity) fun i => (geom_bounds hp _).2.2

theorem good_log_error (e : Bool) (hp : p.Prime) (hs : p ∉ S) (s : Fin (n+1) → ℝ) :
    |log (1+theta r R S e p * beta r p s) - alpha r p s| ≤ 2152 * ((p:ℝ)⁻¹)^2 := by
  obtain ⟨ht0,ht4,ht⟩ := h.theta_bound e hp hs
  obtain ⟨hb0,hb8,hba,hba'⟩ := h.beta_bounds hp hs s
  let y := theta r R S e p * beta r p s
  have h0 : 0 ≤ y := mul_nonneg ht0 hb0
  have h32 : y ≤ 32 * (p:ℝ)⁻¹ :=
    (mul_le_mul_of_nonneg_right ht4 hb0).trans (by linarith)
  have hs2 : y^2 ≤ (32 * (p:ℝ)⁻¹)^2 := by gcongr
  have hd : |y-beta r p s| ≤ 12 * (p:ℝ)⁻¹ * (8 * (p:ℝ)⁻¹) := by
    rw [show y - beta r p s = (theta r R S e p - 1)*beta r p s by unfold y; ring,
      abs_mul,abs_of_nonneg hb0]
    exact mul_le_mul ht hb8 hb0 (by positivity)
  have hl := log_error (y := y) (by linarith)
  change |log (1+y) - alpha r p s| ≤ _
  obtain ⟨hd,hd'⟩ := abs_le.mp hd
  obtain ⟨hl,hl'⟩ := abs_le.mp hl
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end Bounds

end BeyondBox.TwistEuler
