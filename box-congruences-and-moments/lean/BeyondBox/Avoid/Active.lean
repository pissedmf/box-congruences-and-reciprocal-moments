module

public import BeyondBox.Avoid.Forbidden

/-!
# How many parents can meet a rational approximation event?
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

theorem active_count (hb : 2 ≤ (b:ℝ)) (hw : (b:ℝ)^2*W ≤ 1) (hp : 0 < W)
    (hc : 16*(b:ℝ) ≤ (F.step j).X^2) :
    ((F.used j (F.approximations b W)).card:ℝ) ≤
      (F.step j).S.card*(2*(scale F.d*(F.step j).X*(b*(W+3/(F.step j).X^2)))) := by
  let g := F.step j
  let Z := (b:ℝ)*(W+3/g.X^2)
  let f := fun p => small (p^F.d) b (((p^F.d:ℕ):ℝ)*Z)
  have hb' : 0 < (b:ℝ) := by linarith
  have hZ : 0 < Z := by unfold Z; positivity
  apply by_grids (F.tags j _) (f:=f)
  · intro i hi
    have hv := g.valid_label (F.info hi)
    obtain ⟨x,hx,hs⟩ := (mem_filter.mp hi).2
    obtain ⟨hl,hr,ht⟩ := F.located hx.1 j hs
    let q := (F.tag j i).1^F.d
    have hq : 0 < q := pow_pos (g.valid _ hv.1).1.pos _
    have hq' : g.X ≤ (q:ℝ) := by unfold q; rw [Nat.cast_pow]; exact (g.bounds hv.1).1
    have hu := forbidden hb hq (hc.trans (pow_le_pow_left₀ g.positive.le hq' _)) hw hx.2 hl
    obtain ⟨a,ha⟩ := hx.2
    refine ⟨hv.1,strip (a:=a) hv.2.1 hv.2.2.1 hu ?_⟩
    have he : |center F.d (F.tag j i)-(a:ℝ)/b| ≤ W+3/g.X^2 := by
      have hi' := abs_le.mp ha
      change F.value x ≤ _+3/g.X^2 at ht
      exact abs_le.mpr ⟨by linarith,by linarith [show 0 ≤ 3/g.X^2 by positivity]⟩
    have hs' := mul_le_mul_of_nonneg_left he hb'.le
    rw [← abs_of_pos hb',← abs_mul,abs_of_pos hb',mul_sub,mul_div_cancel₀ _ hb'.ne'] at hs'
    exact hs'
  intro p h
  refine (size_small (pow_pos (g.valid _ h).1.pos F.d) b
    (show 0 ≤ ((p^F.d:ℕ):ℝ)*Z by positivity)).trans ?_
  rw [Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (g.bounds h).2 hZ.le) (by norm_num)

theorem active_ratio (hb : 2 ≤ (b:ℝ)) (hw : (b:ℝ)^2*W ≤ 1) (hp : 0 < W)
    (hc : 16*(b:ℝ) ≤ (F.step j).X^2) :
    ((F.used j (F.approximations b W)).card:ℝ)/(F.level (j+1)).size ≤
      64*scale F.d*(F.level j).R*b*(W+3/(F.step j).X^2) := by
  let g := F.step j
  have hm := zero_lt_one.trans_le g.sp
  have hr := g.rp
  have hx := g.positive
  have hc' := scale_pos F.d
  have hv : (g.count:ℝ) ≤ (F.level (j+1)).size := Nat.cast_le.mpr
    (Nat.le_mul_of_pos_left _ (F.level j).hp)
  have hn := g.count_pos
  refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hv) ?_
  rw [div_eq_mul_one_div]
  have h := F.active_count hb hw hp hc
  refine (mul_le_mul h g.mass (by positivity) (by positivity)).trans ?_
  unfold g at hx hm ⊢
  field_simp
  norm_num

end Family

end Cantor

end Correlation

end BeyondBox.Pairs
