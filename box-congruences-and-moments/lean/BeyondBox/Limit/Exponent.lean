module

public import BeyondBox.Limit.Shadow
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith

/-!
# Irrationality exponent strictly below three
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins BeyondBox.Pairs.Dilation
open scoped Topology

namespace Limit

variable {α u l A B C X δ t c ε η : ℝ} {r : ℚ} {P Q : ℕ → Prop} {w i j : ℕ}

variable {R : ℝ → ℝ → Prop}

variable {κ : ℝ}

/-- A gap below exponent three. Mathlib allows a constant in the
inequality defining LiouvilleWith. That constant is immaterial
when the exponent is allowed to vary in an open interval. -/
def Below (α : ℝ) :=
  Irrational α ∧ ∃ κ : ℝ, 1 < κ ∧ κ < 3 ∧ ¬ LiouvilleWith κ α

theorem Below.times (h : Below α) {d : ℕ} (hd : d ≠ 0) : Below (α*d) := by
  obtain ⟨hi,κ,hκ,hκ',hh⟩ := h
  exact ⟨hi.mul_natCast hd,κ,hκ,hκ',mt (LiouvilleWith.mul_nat_iff hd).mp hh⟩

theorem isolated (hi : Irrational α) :
    ∃ η : ℝ, 0 < η ∧ ∀ z : ℤ, η ≤ |α-z| := by
  have hl : (⌊α⌋:ℝ) < α := lt_of_le_of_ne (Int.floor_le α) (hi.ne_int _).symm
  have hu := Int.lt_floor_add_one α
  refine ⟨min (α-⌊α⌋) (⌊α⌋+1-α),lt_min (by linarith) (by linarith),?_⟩
  intro z
  rcases le_or_gt z ⌊α⌋ with hz|hz
  · exact le_trans (min_le_left _ _) (le_trans
      (sub_le_sub_left (Int.cast_le (R:=ℝ) |>.mpr hz) _) (le_abs_self _))
  have he : (⌊α⌋:ℝ)+1 ≤ z := by exact_mod_cast Int.add_one_le_of_lt hz
  exact (min_le_right _ _).trans ((show (⌊α⌋:ℝ)+1-α ≤ -(α-z) by linarith).trans
    (neg_le_abs _))

theorem escape (hi : Irrational α) (D : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ r : ℚ, |α*r.den-r.num| ≤ 1/X → D ≤ r.den := by
  have hh (d : ℕ) (hd : d ∈ segmentN D) :
      ∀ᶠ X : ℝ in atTop, ∀ z : ℤ, 1/X < |α*d-z| := by
    obtain ⟨η,hη,hu⟩ := isolated (hi.mul_natCast (show 0 < d from (mem_Icc.mp hd).1).ne')
    have ht := (tendsto_id (α:=ℝ) (x:=atTop)).const_div_atTop 1
    filter_upwards [ht.eventually (gt_mem_nhds hη)] with X hx
    exact fun z => lt_of_lt_of_le hx (hu z)
  filter_upwards [(eventually_all_finset _).mpr hh] with X he
  intro r hr
  exact le_of_not_ge fun hp => (he r.den (mem_Icc.mpr ⟨r.den_pos,hp⟩) r.num).not_ge hr

theorem lower (hi : Irrational α) (hc : ¬ LiouvilleWith κ α) :
    ∀ᶠ X : ℝ in atTop, ∀ r : ℚ, |α*r.den-r.num| ≤ 1/X →
      X ≤ exp ((κ-1)*log r.den) := by
  have hn : ¬ ∃ᶠ n : ℕ in atTop, ∃ m : ℤ, α ≠ m / n ∧ |α - m / n| < 1 / (n:ℝ)^κ :=
    fun h => hc ⟨1,h⟩
  obtain ⟨D,hh⟩ := eventually_atTop.mp (not_frequently.mp hn)
  filter_upwards [escape hi D,eventually_gt_atTop (0:ℝ)] with X he hx
  intro r hr
  have hp : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hz : α ≠ (r.num:ℝ)/r.den := by rw [← Rat.cast_def]; exact hi.ne_rat _
  have hb : 1/(r.den:ℝ)^κ ≤ |α-r.num/r.den| :=
    le_of_not_gt fun h => hh r.den (he _ hr) ⟨r.num,hz,h⟩
  rw [sub_div' hp.ne'] at hb
  rw [abs_div,abs_of_pos hp,rpow_def_of_pos hp] at hb
  have ha := hb.trans (div_le_div_of_nonneg_right hr hp.le)
  rw [← div_mul_eq_div_div,one_div_le_one_div (exp_pos _) (by positivity),mul_comm X] at ha
  rw [sub_mul,one_mul,exp_sub,exp_log hp,le_div_iff₀ hp,mul_comm κ,mul_comm X]
  exact ha

end Limit

end BeyondBox.Pairs
