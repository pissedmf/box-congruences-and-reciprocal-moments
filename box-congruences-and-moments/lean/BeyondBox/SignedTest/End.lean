module

public import BeyondBox.SignedTest.Step
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Passing from the end estimate to a finite induction on the scale
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest


open MultiplierMoment Filter

variable {N M K q : ℕ} {a : ℤ} {r b C ε c e : ℝ}

theorem radius_large (hb : 0 < b) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, A ≤ radius N b := by
  have ht : Tendsto (fun N : ℕ => radius N b) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < b/2 by positivity)).comp tendsto_natCast_atTop_atTop
  exact ht.eventually (eventually_ge_atTop A)

theorem Parameters.eventual (hp : Parameters b C ε c) :
    ∀ᶠ N : ℕ in atTop, Room N C (radius N b) ε c := by
  have he := hp.epos
  have hc := hp.cpos
  filter_upwards [radius_large hp.bpos 2,radius_large hp.bpos C,
    radius_large hp.bpos (1/ε),radius_large hp.bpos (1/c),
    eventually_ge_atTop (1:ℕ)] with N h₁ h₂ h₃ h₄ h₅
  have hr : 1 ≤ radius N b := by linarith
  refine ⟨h₁,?_,h₂,(div_le_iff₀' he).mp h₃,?_⟩
  · have hN : (1:ℝ) ≤ N := by exact_mod_cast h₅
    simpa [radius] using Real.rpow_le_rpow_of_exponent_le hN
      (show b/2 ≤ 1 by linarith [hp.bsmall])
  exact (div_le_iff₀' hc).mp (h₄.trans (by
    simpa using pow_le_pow_right₀ hr (show 1 ≤ 4 by norm_num)))

theorem eventually_small (hb : 0 < b) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, 1 / radius N b ≤ e := by
  filter_upwards [radius_large hb (1/e)] with N hn
  have hr := (one_div_pos.mpr he).trans_le hn
  exact (div_le_iff₀' hr).mpr ((div_le_iff₀ he).mp hn)

private theorem end_arithmetic {M N K q C r t e : ℝ}
    (hC : 0 < C) (hN : 0 < N) (hq : 0 < q) (hK : 0 < K)
    (hr : 0 < r) (ht : 0 < t) (he : 0 < e)
    (hl : N / C ≤ M) (hm : q*r ≤ N^2) (hk : r ≤ K)
    (hx : q*r ≤ K*N) (hsmall : 3*C*t ≤ e*r) :
    t*(N + K + N^2/q) / (M*N*K/q) ≤ e := by
  have hM := (div_pos hN hC).trans_le hl
  rw [div_le_iff₀ (by positivity),← mul_div_assoc,le_div_iff₀ hq,
    mul_assoc t,show (N+K+N^2/q)*q = N*q+K*q+N^2 by rw [add_mul,add_mul,div_mul_cancel₀ _ hq.ne']]
  have h₁ := mul_le_mul_of_nonneg_left hx hN.le
  have h₂ := mul_le_mul_of_nonneg_left hm hK.le
  have h₃ := mul_le_mul_of_nonneg_left hk (sq_nonneg N)
  have h₄ : (N*q + K*q + N^2)*r ≤ 3*N^2*K := by linarith
  have h₅ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hC).mp hl)
    (show 0 ≤ N*K by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < r*C by positivity)
  have h₆ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ t*C by positivity)
  have h₇ := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ N^2*K by positivity)
  have h₈ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ e*r by positivity)
  linarith only [h₆,h₇,h₈]

/-- The low-ratio case includes arbitrary large target lengths. -/
theorem end_of_small_ratio (hE : EndBound) (hC : 1 ≤ C) (hb : 0 < b)
    (he : 0 < e) : ∀ᶠ N : ℕ in atTop, ∀ (M K q : ℕ) (a : ℤ),
    Scale N M K q a C (radius N b) → ¬ Hard N K q (radius N b) → |E q a M N K| ≤ e := by
  have hC' : 0 < C := by linarith
  have hb' : 0 < b/2 := by positivity
  filter_upwards [eventually_gt_atTop (0:ℕ),radius_large hb C,
    radius_large hb' (3*C/e), hE C (b/2/2) hC (by positivity)] with N hN hr ht h
  intro M K q a hd hh
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have ht' : 0 < radius N (b/2) := by unfold radius; positivity
  have hr' : 1 ≤ radius N b := hC.trans hr
  have hq := hd.modulus' hr'
  have hK := hd.Kpos (hC'.trans_le hr)
  have hk : radius N b ≤ K :=
    le_trans (by simpa using pow_le_pow_right₀ hr' (show 1 ≤ 20 by norm_num)) hd.length
  have hsq : radius N (b/2) * radius N (b/2) = radius N b := by
    unfold radius
    rw [← Real.rpow_add hN',show b/2/2+b/2/2 = b/2 by ring]
  have hsm : 3*C*radius N (b/2) ≤ e*radius N b := by
    have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp ht) ht'.le
    rw [← hsq]
    linarith only [hm]
  apply (h M K q a hd.lo hd.hi hK hd.qpos (below_product hC' hr hd.lo hq) hd.cop).trans
  exact end_arithmetic hC' hN' (Nat.cast_pos.mpr hd.qpos) (Nat.cast_pos.mpr hK)
    (hC'.trans_le hr) ht' he hd.lo hq hk (le_of_not_gt hh) hsm

/-- If a fixed power of the contraction exceeds `N²`, all admissible
initial data have enough steps in the induction. -/
theorem choose_steps (hb : 0 < b) : ∃ n : ℕ, 2 < b/2*n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / (b/2))
  exact ⟨n,(div_lt_iff₀' (show 0 < b/2 by positivity)).mp hn⟩

theorem Scale.budget {n : ℕ} (hn : 2 < b/2*n) (hN : 1 < (N:ℝ))
    (hr : 1 ≤ radius N b) (hd : Scale N M K q a C (radius N b)) :
    (q:ℝ) ≤ K*radius N b^n := by
  have h₁ := (le_mul_of_one_le_right (Nat.cast_nonneg q) hr).trans (hd.modulus' hr)
  have h₂ : (N:ℝ)^2 ≤ radius N b^n := by
    rw [scale_power,← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hN.le hn.le
  exact (h₁.trans h₂).trans (le_mul_of_one_le_left
    (by unfold radius; positivity) ((one_le_pow₀ hr).trans hd.length))

end BeyondBox.SignedTest
