module

public import BeyondBox.TwistExtended.Regular
public import BeyondBox.TwistExtended.Discard

/-!
# The long-range census and its full sieve frames
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory
open scoped Classical

namespace BeyondBox.TwistExtended

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open BeyondBox.TwistCensus.Branch BeyondBox.TwistEuler

open scoped Topology

variable {A B : ℤ} (hd : 4*A^3+27*B^2 ≠ 0)
  (F : Dedekind (colors hd).r (colors hd).bad) {α : ℝ}

def MinimaEstimate : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in atTop, ∀ S : Finset (Item hd),
    Regular hd X S → Nonempty (Minima S H (TwistLong.weight A B)
      (lam hd) X (X^(lossExp η)))

set_option maxHeartbeats 800000 in
theorem eventual_frames (ha : 0 < α) (hb : α ≤ 1/8)
    (planar : TwistMinimum.Planar A B) (minimum : MinimaEstimate hd) :
    ∃ C E : ℝ, 0 < C ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ X in atTop,
      Nonempty (Frame ((colors hd).model hd F) (J A B) Root H (TwistLong.weight A B)
        (realQ A B) true α η X C E z (countA A B α X) (X^(lossExp η))) := by
  obtain ⟨C,E,hC,h⟩ := TwistCensus.physical ((colors hd).labels hd F) hd ha hb
  refine ⟨C,E,hC,?_⟩
  filter_upwards [h, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with η h h0 h1
  have hη : 0 < η := h0
  have hη' : η < 1 := h1
  have hs : ∀ᶠ X in atTop, Sharp A B η X := planar η hη hη'
  filter_upwards [h, eventually_margins (long:=true) ha hb (by simp) hη hη',
    hs, eventual_allowance hd hη, (colors hd).eventual_lifts hd hη, minimum η hη]
    with X hg hm hP hz hl hmin
  obtain ⟨G₀⟩ := hg
  obtain ⟨M,Z⟩ := hz
  obtain ⟨L⟩ := hmin _ (regular_rows hd F G₀ hη hm hP)
  exact ⟨{
    census := G₀.census
    rows := rows hd F G₀ hη hm hP
    lam := lam hd
    torsion := G₀.torsion
    lifts := fun q _ k hk => hl q k hk
    lower := minimum_lower hd F G₀ hη hm hP
    discrepancy := fun _ _ => le_rfl
    short := fun bad => nomatch bad
    height := fun _ => long_data hd F G₀ hη hm hP Z
    minima := fun _ => L
  }⟩

theorem long_input (ha : 0 < α) (hb : α ≤ 1/8)
    (planar : TwistMinimum.Planar A B) (minimum : MinimaEstimate hd)
    (box : TwistKummer.BoxBound H (TwistLong.weight A B)) :
    Nonempty (SieveData A B (J A B) (shortConstant hd F) α true) := by
  obtain ⟨C,E,hC,h⟩ := eventual_frames hd F ha hb planar minimum
  refine ⟨{
    P := TwistEuler.P (factorCount A B) (colors hd).bad
    V := Vec
    W := Root
    countable := inferInstance
    T := (colors hd).model hd F
    normal := ?_
    short := by simp
    C := C
    E := E
    z := z
    pos := hC
    primitive := z_range
    height := H
    square := TwistLong.weight A B
    box := fun _ => box
    frames := h
  }⟩
  have hj : 0 < branchCount A B := Nat.succ_pos _
  unfold shortConstant
  rw [mul_div_cancel₀ _ (by positivity)]

end BeyondBox.TwistExtended
