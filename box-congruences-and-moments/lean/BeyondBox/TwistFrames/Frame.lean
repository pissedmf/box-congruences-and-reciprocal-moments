module

public import BeyondBox.TwistFrames.Discard
public import BeyondBox.TwistCensus.Main

/-!
# Construction of the short-range frames
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections

open BeyondBox.TwistEuler

variable {n : ℕ} {A B : ℤ} {J : Finset (Fin (n+1))} (D : Colors A B J)

namespace Colors

open scoped Topology

variable (hd : 4*A^3+27*B^2 ≠ 0) (F : Dedekind D.r D.bad) {α η : ℝ}

include hd in
theorem eventual_lifts (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ (q : P n D.bad) (k : ℕ), 0 < k →
      ((D.lift q k).card:ℝ) ≤ X^(lossExp η) * b D.r (R A B) q * m q * (k:ℝ)^(lossExp η) := by
  have he : 0 < lossExp η := by unfold lossExp; positivity
  obtain ⟨L,_,hl⟩ := D.lift_subpower hd he
  filter_upwards [(tendsto_rpow_atTop he).eventually (eventually_ge_atTop L)] with X hX
  intro q k hk
  have hb : 0 ≤ b D.r (R A B) q := by rw [D.b_eq]; positivity
  exact (hl q k hk).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hX hb) (Nat.cast_nonneg _)) (by positivity))

set_option maxHeartbeats 800000 in
theorem eventual_frames (ha : 0 < α) (hb : α ≤ 1/88) :
    ∃ C E : ℝ, 0 < C ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ X in atTop,
      Nonempty (Frame (D.model hd F) J Root H (fun v => (sq A B v:ℝ))
        (realQ A B) false α η X C E z (countA A B α X) (X^(lossExp η))) := by
  have hc : α ≤ 1/8 := by linarith
  obtain ⟨C,E,hC,h⟩ := TwistCensus.physical (D.labels hd F) hd ha hc
  refine ⟨C,E,hC,?_⟩
  filter_upwards [h, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with η h h0 h1
  have hη : 0 < η := h0
  have hη' : η < 1 := h1
  filter_upwards [h, eventually_margins (long:=false) ha hc (fun _ => hb) hη hη',
    eventual_planar A B hη hη', eventual_allowance hd hη, D.eventual_lifts hd hη]
    with X hg hm hP hz hl
  obtain ⟨G₀⟩ := hg
  obtain ⟨M,Z⟩ := hz
  refine ⟨{
    census := G₀.census
    rows := D.rows hd F G₀ hη hm hP
    lam := fun _ => 1
    torsion := G₀.torsion
    lifts := fun q _ k hk => hl q k hk
    lower := fun _ _ => le_rfl
    discrepancy := ?_
    short := fun _ => D.short_data hd F G₀ hη hm hP Z ha
    height := by simp
    minima := fun bad => nomatch bad
  }⟩
  intro y _
  rw [div_one]
  exact le_rfl

end Colors

end BeyondBox.TwistFrames
