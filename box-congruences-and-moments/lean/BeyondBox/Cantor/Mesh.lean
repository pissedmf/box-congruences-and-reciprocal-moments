module

public import BeyondBox.Cantor.Mass

/-!
# A conditional mesh bound from the full grids before pruning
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

namespace Family

variable (F : Family)

open MeasureTheory

variable {E : Set ℝ} {l : Label}

def used (j : ℕ) (E : Set ℝ) := (F.level (j+1)).active E

def tag (j i : ℕ) := (F.level j).label (F.step j) i

theorem tags (j : ℕ) (E : Set ℝ) : Set.InjOn (F.tag j) (F.used j E) :=
  (F.level j).label_inj (F.step j) |>.mono (fun _ h => (mem_filter.mp h).1)

theorem info (hi : i ∈ F.used j E) :
    F.tag j i ∈ (F.step j).choices ((F.level j).start (i/(F.step j).count)) :=
  (F.level j).valid (F.step j) (mem_range.mp (mem_filter.mp hi).1)

theorem located (hx : x ∈ unit) (j : ℕ) (hi : (F.level (j+1)).slot x = i) :
    F.value x ∈ interval ((F.tag j i).1^F.d) (F.tag j i).2 ∧
    center F.d (F.tag j i) ≤ F.value x ∧
    F.value x ≤ center F.d (F.tag j i)+3/(F.step j).X^2 := by
  subst i
  exact (F.step j).location
    ((F.level j).valid (F.step j) ((F.level (j+1)).slot_lt hx)) (F.inside hx (j+1))

theorem mesh_count (he : E ⊆ unit) (ht : 0 ≤ t)
    (h : ∀ y ∈ E, |F.value y-x| ≤ t) (j : ℕ) :
    ((F.used j E).card:ℝ) ≤
      (F.step j).S.card*(8*scale F.d*((F.step j).X*t+1)) := by
  let g := F.step j
  let f := fun p : ℕ => band (p^F.d) (x-t-3/g.X^2) (x+t+1/g.X)
  have hp := g.positive
  have hs := scale_one F.d
  have hc := scale_pos F.d
  have hr : 0 < 1/g.X := by positivity
  apply by_grids (F.tags j E) (f:=f)
  · intro i hi
    have hv := g.valid_label (F.info hi)
    obtain ⟨y,hy,hi'⟩ := (mem_filter.mp hi).2
    have hm := (F.located (he hy) j hi').2
    have ht' := abs_le.mp (h y hy)
    exact ⟨hv.1,mem_filter.mpr ⟨hv.2.1,show center F.d (F.tag j i) ∈
      Set.Ico (x-t-3/g.X^2) (x+t+1/g.X) from
      ⟨by linarith [hm.2],by linarith [hm.1]⟩⟩⟩
  intro p hh
  have hi : 3/g.X^2 ≤ 1/g.X := by field_simp; linarith [g.big]
  have hb : x-t-3/g.X^2 ≤ x+t+1/g.X := by linarith [show 0 ≤ 3/g.X^2 by positivity]
  refine (band_upper _ hb).trans ?_
  rw [Nat.cast_pow]
  have hu := mul_le_mul (show x+t+1/g.X-(x-t-3/g.X^2) ≤ 2*t+2/g.X by rw [show 2/g.X=2*(1/g.X) by ring]; linarith)
    (g.bounds hh).2 (by positivity) (by positivity)
  refine le_trans (add_le_add_left hu _) ?_
  change _ ≤ 8*scale F.d*(g.X*t+1)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hs hp.le,
    show 0 ≤ scale F.d*g.X^2*t by positivity]

theorem mesh (he : E ⊆ unit) (ht : 0 ≤ t)
    (h : ∀ y ∈ E, |F.value y-x| ≤ t) (j : ℕ) :
    volume.real E ≤ 256*scale F.d*(F.level j).R*(t+1/(F.step j).X)/(F.level j).size := by
  let g := F.step j
  let s := F.level j
  have hr := s.rp
  have hx := g.positive
  have hm := zero_lt_one.trans_le g.sp
  have hp := s.hp
  have hc := g.count_pos
  have hu := scale_pos F.d
  refine ((F.level (j+1)).bound he).trans ?_
  change ((F.used j E).card:ℝ)/↑(s.size*g.count) ≤ 256*scale F.d*s.R*(t+1/g.X)/s.size
  rw [Nat.cast_mul,mul_comm (s.size:ℝ),← div_div,div_le_div_iff_of_pos_right
    (by positivity : 0 < (s.size:ℝ)),div_eq_mul_one_div]
  refine (mul_le_mul (F.mesh_count he ht h j) g.mass (by positivity) (by positivity)).trans ?_
  change g.S.card*(8*scale F.d*(g.X*t+1))*(32*s.R/(g.S.card*g.X)) ≤ _
  field_simp
  norm_num

end Family

end Cantor

end Correlation

end BeyondBox.Pairs
