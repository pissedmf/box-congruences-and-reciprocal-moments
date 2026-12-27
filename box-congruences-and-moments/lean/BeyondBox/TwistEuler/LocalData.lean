module

public import BeyondBox.TwistEuler.Modulus
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The initial Euler factors and the bounded exceptional set
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistEuler

open Real Filter

variable {n : ℕ} {r : ℕ → Fin (n+1) → ℕ} {R : ℕ → ℕ → ℕ} {S : Finset ℕ}

/-- Elementary arithmetic bounds for primitive projective root counts.
The exponent h in R is half the exponent of the modulus. -/
structure Bounds (r : ℕ → Fin (n+1) → ℕ) (R : ℕ → ℕ → ℕ) (S : Finset ℕ) : Prop where
  total : ∀ p : ℕ, p.Prime → p ∉ S → ∑ i, r p i ≤ 4
  first : ∀ p : ℕ, p.Prime → p ∈ S → R p 1 < p*(p+1)
  lift : ∀ p : ℕ, p.Prime → p ∈ S → ∀ h : ℕ, 0 < h → R p (h+1) ≤ p^2 * R p h
  bounded : ∀ p : ℕ, p.Prime → p ∈ S → ∃ D : ℕ, ∀ h : ℕ, 0 < h → R p h ≤ D

variable {p : ℕ}

theorem inv_le_half (hp : p.Prime) : (p:ℝ)⁻¹ ≤ 1/2 := by
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)

theorem good_zero (hp : p.Prime) (hs : p ∉ S) :
    z0 r R S p = 1 - ((p:ℝ)⁻¹)^2 - (1-(p:ℝ)⁻¹) * ((p:ℝ)⁻¹)^2 * ∑ i, (r p i:ℝ) := by
  simp [z0,hp,density,rootCount,hs,inv_pow]

namespace Bounds

variable (h : Bounds r R S)
include h

theorem good_total (hp : p.Prime) (hs : p ∉ S) : (∑ i, (r p i:ℝ)) ≤ 4 := by
  exact_mod_cast h.total p hp hs

theorem lower (hp : p.Prime) (hs : p ∉ S) : 1/4 ≤ z0 r R S p := by
  rw [good_zero hp hs]
  let x := (p:ℝ)⁻¹
  have h0 : 0 ≤ x := by unfold x; positivity
  have hx : x ≤ 1/2 := inv_le_half hp
  have hc : (1-x)*x^2 * (∑ i, (r p i:ℝ)) ≤ (1-x)*x^2 * 4 :=
    mul_le_mul_of_nonneg_left (h.good_total hp hs) (mul_nonneg (by linarith) (sq_nonneg _))
  change 1/4 ≤ 1-x^2 - (1-x)*x^2 * _
  have hy : 1/2 ≤ 1+x-4*x^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ 1-x by linarith)]

theorem z0_pos (p : ℕ) : 0 < z0 r R S p := by
  by_cases hp : p.Prime
  · by_cases hs : p ∈ S
    · have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
      have h0 : 0 < (p:ℝ) := by linarith
      have hh : (R p 1:ℝ) < p*((p:ℝ)+1) := by exact_mod_cast h.first p hp hs
      simp only [z0,hp,ite_true,density,one_ne_zero,ite_false,rootCount,hs,mul_one]
      field_simp
      nlinarith [mul_pos (sub_pos.mpr hp') (sub_pos.mpr hh)]
    · exact lt_of_lt_of_le (by norm_num) (h.lower hp hs)
  · simp [z0,hp]

theorem zero_error (hp : p.Prime) (hs : p ∉ S) :
    |z0 r R S p - 1| ≤ 5 * ((p:ℝ)⁻¹)^2 := by
  rw [good_zero hp hs]
  let x := (p:ℝ)⁻¹
  have hx : x ≤ 1/2 := inv_le_half hp
  have hn : 0 ≤ x := by unfold x; positivity
  have hw : 0 ≤ (1-x)*x^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left (h.good_total hp hs) hw
  have h2 := mul_nonneg hw (sum_nonneg (s := univ) (f := fun i => (r p i:ℝ)) (by intros; positivity))
  change |1-x^2 - (1-x)*x^2*(∑ i, (r p i:ℝ)) - 1| ≤ 5*x^2
  exact abs_le.mpr ⟨by nlinarith [mul_nonneg hn (sq_nonneg x)],by nlinarith⟩

theorem initial_pos : 0 < ∏' p, z0 r R S p := by
  have hs : Summable (fun p => z0 r R S p - 1) := by
    refine Summable.of_norm_bounded_eventually_nat
      (((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)).mul_left 5) ?_
    filter_upwards [eventually_gt_atTop (S.sup id)] with p hp
    by_cases hpr : p.Prime
    · have hne : p ∉ S := fun hmem => hp.not_ge (le_sup (f := id) hmem)
      simpa only [Real.norm_eq_abs, inv_pow] using h.zero_error hpr hne
    · simp [z0,hpr]
  have hh : Summable (fun p => log (z0 r R S p)) := by
    simpa only [show ∀ (a : ℝ), 1 + (a-1) = a by intro; ring] using Real.summable_log_one_add_of_summable hs
  have ht : HasProd (z0 r R S) (exp (∑' p, log (z0 r R S p))) := by
    change Tendsto (fun s : Finset ℕ => ∏ p ∈ s, z0 r R S p) atTop _
    refine (continuous_exp.continuousAt.tendsto.comp hh.hasSum).congr' ?_
    exact Eventually.of_forall fun s => by
      simp only [Function.comp_apply,exp_sum,exp_log (h.z0_pos _)]
  rw [ht.tprod_eq]
  exact exp_pos _

end Bounds

end BeyondBox.TwistEuler
