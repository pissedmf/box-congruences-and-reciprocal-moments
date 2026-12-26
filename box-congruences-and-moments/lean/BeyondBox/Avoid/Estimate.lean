module

public import BeyondBox.Avoid.Active

/-!
# The rational approximation estimate across the two denominator ranges
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc
open scoped Topology ContDiff ENNReal

namespace Correlation

variable {k d p q n m i j u v w L N : ℕ} {α x y z R A B C D t ε : ℝ} {a : ℤ}

open Grids
namespace Cantor

variable {b M P r : ℕ} {U V X Y Z Δ : ℝ}

open MeasureTheory

variable {E : Set ℝ} {l : Label} {W : ℝ}

namespace Family

variable (F : Family)

theorem all_cost (hb : 0 < (b:ℝ))
    (hw : b*W ≤ 1) (hl : 1/(F.step (j+1)).X ≤ W) :
    volume.real (F.approximations b W) ≤
      ((F.used j (F.approximations b W)).card:ℝ)/(F.level (j+1)).size *
        ((b+4*(F.level (j+1)).R)*512*scale F.d*W) := by
  let s := F.level (j+1)
  let E := F.approximations b W
  have he : E ⊆ unit := F.sub_unit
  have ht := cost (s.active E) (fun i => {x | s.slot x = i}) he
    (fun x hx => ⟨_,s.at_slot he hx,rfl⟩)
    (fun i _ => F.local_cost (E:= E ∩ {x | s.slot x = i})
      (fun _ h => h.1) hb hw hl (i:=i) (fun _ h => h.2))
  have hr := (F.level (j+1)).rp
  refine ht.trans_eq ?_
  unfold used s E
  field_simp

theorem estimate (hb : 2 ≤ (b:ℝ)) (hw : (b:ℝ)^2*W ≤ 1)
    (hl : 1/(F.step (j+1)).X ≤ W) :
    volume.real (F.approximations b W) ≤
      1000000*scale F.d^4*(F.level j).R*b*W := by
  let g := F.step j
  let C := scale F.d
  let R := (F.level j).R
  let X := g.X
  let R' := (F.level (j+1)).R
  have he : R' = (C*X)^2 := rfl
  have hs : 1 ≤ C := scale_one _
  have hc : 0 < C := zero_lt_one.trans_le hs
  have hr : 1 ≤ R := g.base
  have hr' : 0 < R := zero_lt_one.trans_le hr
  have hx : 0 < X := g.positive
  have hR : X^2 ≤ R' := g.next_lower
  have hp := (F.step (j+1)).positive
  have hW : 0 < W := (by positivity : 0 < 1/(F.step (j+1)).X).trans_le hl
  have hb' : 0 < (b:ℝ) := by linarith
  have hw' : (b:ℝ)*W ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right (show (b:ℝ) ≤ (b:ℝ)^2 by nlinarith) hW.le]
  let E := F.approximations b W
  let ratio := ((F.used j E).card:ℝ)/(F.level (j+1)).size
  have ht : volume.real E ≤ ratio*((b+4*R')*512*C*W) := F.all_cost hb' hw' hl
  have hq : volume.real E ≤ ratio := (F.level (j+1)).bound F.sub_unit
  change volume.real E ≤ 1000000*C^4*R*b*W
  rcases le_total (16*(b:ℝ)) (X^2) with h|h
  · have hg : ratio ≤ 64*C*R*b*(W+3/X^2) := F.active_ratio hb hw hW h
    rcases le_total (1/X^2) W with h₁|h₁
    · refine hq.trans (hg.trans ?_)
      have h₂ : W+3/X^2 ≤ 4*W := by rw [show 3/X^2=3*(1/X^2) by ring]; linarith
      refine (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 64*C*R*b)).trans ?_
      have hl : C ≤ C^4 := le_self_pow₀ hs (by decide)
      linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ R*b*W by positivity),
        show 0 < C*R*b*W by positivity]
    have h₂ : W+3/X^2 ≤ 4/X^2 := by
      rw [show 4/X^2=1/X^2+3/X^2 by ring]; gcongr
    have h₃ : b+4*R' ≤ 5*(C*X)^2 := by nlinarith
    refine ht.trans ((mul_le_mul
      (hg.trans (mul_le_mul_of_nonneg_left h₂ (by positivity)))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h₃ (by norm_num : (0:ℝ) ≤ 512)) hc.le) hW.le)
      (by have : 0 < R' := by rw [he]; positivity
          positivity) (by positivity)).trans ?_)
    field_simp
    norm_num
  have h₄ : ratio ≤ 1 := by
    have hu := (F.level (j+1)).hp
    refine (div_le_one (by positivity : 0 < ((F.level (j+1)).size:ℝ))).mpr ?_
    exact Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans_eq (card_range _))
  have h₅ : b+4*R' ≤ 65*C^2*b := by
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg C),
      mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) hs) hb'.le]
  have hrp : 0 < R' := by rw [he]; positivity
  refine ht.trans ((mul_le_mul h₄
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₅ (by norm_num : (0:ℝ) ≤ 512)) hc.le) hW.le)
    (by positivity) zero_le_one).trans ?_)
  have hz : C^3 ≤ C^4*R := le_trans (pow_le_pow_right₀ hs (by decide : 3 ≤ 4))
    (le_mul_of_one_le_right (by positivity) hr)
  linarith [mul_le_mul_of_nonneg_right hz (show 0 ≤ (b:ℝ)*W by positivity),
    show 0 < C^3*b*W by positivity]

end Family

end Cantor

end Correlation

end BeyondBox.Pairs
