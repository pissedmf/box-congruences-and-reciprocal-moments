module

public import BeyondBox.Cantor.Mesh

/-!
# Local cost of proximity to fractions with a fixed denominator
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

def closeTo (b : ℕ) (W z : ℝ) := ∃ a : ℤ, |z-(a:ℝ)/b| ≤ W

namespace Family

variable (F : Family) {E : Set ℝ} {W : ℝ}

def approximations (b : ℕ) (W : ℝ) := {x ∈ unit | closeTo b W (F.value x)}

theorem sub_unit : F.approximations b W ⊆ unit := fun _ h => h.1

theorem local_cost (he : E ⊆ F.approximations b W) (hb : 0 < (b:ℝ))
    (hw : b*W ≤ 1) (hl : 1/(F.step j).X ≤ W) (hi : ∀ x ∈ E, (F.level j).slot x = i) :
    volume.real E ≤ ((b:ℝ)/(F.level j).R+4) *
      (512*scale F.d*(F.level j).R*W/(F.level j).size) := by
  let s := F.level j
  let a := s.start i
  let T := integers (a*b-1) (a*b+b/s.R+2)
  have hx := (F.step j).positive
  have hp := s.rp
  have hc := scale_pos F.d
  have hW : 0 < W := (by positivity : 0 < 1/(F.step j).X).trans_le hl
  have ho : (T.card:ℝ) ≤ (b:ℝ)/s.R+4 := by
    refine (upper_count (by linarith [show 0 < (b:ℝ)/s.R by positivity])).trans ?_
    linarith
  have hE := he.trans F.sub_unit
  let Z := 512*scale F.d*s.R*W/s.size
  have hz : 0 ≤ Z := by unfold Z; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ho hz)
  refine cost T (fun t => {x | |F.value x-(t:ℝ)/b| ≤ W}) hE ?_ ?_
  · intro x h
    obtain ⟨t,ht⟩ := (he h).2
    refine ⟨t,?_,ht⟩
    have hv := F.inside (hE h) j
    rw [hi x h] at hv
    change F.value x ∈ Set.Icc a (a+1/s.R) at hv
    have h₁ : (F.value x-W)*b ≤ t := (le_div_iff₀ hb).mp (by linarith [abs_le.mp ht])
    have h₂ : (t:ℝ) ≤ (F.value x+W)*b := (div_le_iff₀ hb).mp (by linarith [abs_le.mp ht])
    have hu := mul_le_mul_of_nonneg_right hv.2 hb.le
    rw [add_mul,one_div,inv_mul_eq_div] at hu
    rw [mem_integers,Set.mem_Ico]
    exact ⟨by linarith [mul_le_mul_of_nonneg_right hv.1 hb.le],by linarith⟩
  intro t _
  refine (F.mesh (E:=E ∩ {x | |F.value x-(t:ℝ)/b| ≤ W}) (x := (t:ℝ)/b) (fun _ h => hE h.1) hW.le (fun _ h => h.2) j).trans ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change 256*scale F.d*s.R*(W+1/(F.step j).X) ≤ _
  linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ scale F.d*s.R by positivity)]

end Family

end Cantor

end Correlation

end BeyondBox.Pairs
