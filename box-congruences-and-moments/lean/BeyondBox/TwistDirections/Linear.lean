module

public import BeyondBox.TwistDirections.Profiles

/-!
# Removing exterior faces and absorbing the moving height cutoff
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.TwistDirections

namespace Profiles

variable {n : ℕ} {P : Type*} (T : Profiles n P)

def dilation (X : ℝ) (p : P) := Real.sqrt (Real.sqrt X * (T.m p : ℝ))

theorem dilation_pos {X : ℝ} (hX : 0 < X) (p : P) : 0 < T.dilation X p := by
  have := T.mpos p
  unfold dilation
  positivity

theorem dilation_sq {X : ℝ} (hX : 0 < X) (p : P) :
    T.dilation X p ^ 2 = Real.sqrt X * T.m p :=
  Real.sq_sqrt (by positivity)

theorem log_dilation {X : ℝ} (hX : 1 < X) (p : P) :
    Real.log (T.dilation X p) =
      (1/4 + total (exponents T.good X p)/2) * Real.log X + Real.log (T.bad p)/2 := by
  have hx : 0 < X := by linarith
  have hm : (T.m p : ℝ) ≠ 0 := by exact_mod_cast (T.mpos p).ne'
  have hi : ∀ i, (T.good p i : ℝ) ≠ 0 := fun i => by exact_mod_cast (T.pos p i).ne'
  have hb : (T.bad p : ℝ) ≠ 0 := by exact_mod_cast (T.badpos p).ne'
  rw [dilation, Real.log_sqrt (by positivity), Real.log_mul (by positivity) hm,
    Real.log_sqrt hx.le, m, modulus, Nat.cast_mul, Nat.cast_prod,
    Real.log_mul hb (prod_ne_zero_iff.mpr (fun i _ => hi i)), Real.log_prod (fun i _ => hi i)]
  unfold total exponents
  rw [← sum_div]
  have := Real.log_pos hX
  field_simp
  ring

variable {J : Finset (Fin n)} {L α η H d C : ℝ}

theorem exterior_height (hη : 0 < η) (hC : 0 < C) :
    ∀ᶠ X in atTop, ∀ p ∈ T.baseSet L η X, p ∉ T.hood J L η X →
      ∀ H : ℝ, (∀ i ∈ J, (T.good p i : ℝ)^2 ≤ C * H) → T.dilation X p / η ≤ H := by
  have ht := Real.tendsto_log_atTop.const_mul_atTop (show 0 < η-η/40 by linarith)
  filter_upwards [eventually_gt_atTop (1:ℝ), ht.eventually
    (eventually_ge_atTop (Real.log C - Real.log η))] with X hX hlog
  intro p hp hp' H hH
  have hx : 0 < X := by linarith
  have hl := Real.log_pos hX
  obtain ⟨⟨⟨hs,hs'⟩,_⟩, hb⟩ := (T.mem _ _ _ _ X hX p).mp hp
  have hface : ∃ i ∈ J, 1/4 + η + total (exponents T.good X p)/2 <
      2 * exponents T.good X p i := by
    by_contra! hr
    exact hp' ((T.mem _ _ _ _ X hX p).mpr ⟨⟨⟨hs, by linarith⟩,hr⟩, hb⟩)
  obtain ⟨i,hi,hf⟩ := hface
  have hbad := Real.log_le_log (show (0:ℝ) < T.bad p by exact_mod_cast T.badpos p) hb
  rw [Real.log_rpow hx] at hbad
  have hii := T.pos p i
  have hk : C * (T.dilation X p / η) ≤ (T.good p i : ℝ)^2 := by
    have hu := T.dilation_pos hx p
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul hC.ne'
      (by positivity), Real.log_div hu.ne' hη.ne', T.log_dilation hX p, Real.log_pow]
    unfold exponents at hf ⊢
    rw [← mul_div_assoc, lt_div_iff₀ hl] at hf
    push_cast
    linarith
  exact le_of_mul_le_mul_left (hk.trans (hH i hi)) hC

theorem interior_height (hη : 0 < η) (hα : 0 < α) (E : ℝ) :
    ∀ᶠ X in atTop, ∀ p ∈ T.core J (4*α) η X, ∀ H d : ℝ, 0 < H →
      H ≤ T.dilation X p / η → η^2 * X ≤ d →
      Real.log H / 2 + E ≤ (1/8+α) * Real.log d := by
  have ht := Real.tendsto_log_atTop.const_mul_atTop (show 0 < 39*η/80 by positivity)
  filter_upwards [eventually_gt_atTop (1:ℝ), ht.eventually
    (eventually_ge_atTop (E - (3/4+2*α)*Real.log η))] with X hX hlog
  intro p hp H d hH hu hd
  have hx : 0 < X := by linarith
  have hl := Real.log_pos hX
  obtain ⟨⟨⟨_,hs⟩,_⟩,hb⟩ := (T.mem _ _ _ _ X hX p).mp hp
  have hbad := Real.log_le_log (show (0:ℝ) < T.bad p by exact_mod_cast T.badpos p) hb
  rw [Real.log_rpow hx] at hbad
  have hd' := Real.log_le_log (show 0 < η^2 * X by positivity) hd
  rw [Real.log_mul (by positivity) hx.ne', Real.log_pow, Nat.cast_ofNat] at hd'
  have hu' := Real.log_le_log hH hu
  rw [Real.log_div (T.dilation_pos hx p).ne' hη.ne', T.log_dilation hX p] at hu'
  linarith [mul_le_mul_of_nonneg_right hs hl.le,
    mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 1/8+α)]

end Profiles

end BeyondBox.TwistDirections
