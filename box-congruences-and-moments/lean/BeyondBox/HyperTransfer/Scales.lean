module

public import BeyondBox.HyperTransfer.Approximation

/-!
# Power scales, bounded dilations and rounded residue lengths
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.HyperTransfer

open scoped Topology

open BeyondBox.HyperTranslate

variable {b c d σ s A B : ℝ} {q H K : ℕ → ℕ} {X Y : ℕ → ℝ}

theorem scale_lower (hq : Tendsto q atTop atTop)
    (h : Tendsto (fun n => log (X n) / log (q n)) atTop (𝓝 b))
    (hx : ∀ᶠ n in atTop, 0 < X n) (hc : c < b) :
    ∀ᶠ n in atTop, (q n : ℝ)^c < X n := by
  filter_upwards [hq.eventually (eventually_gt_atTop 1),hx,
    h.eventually (lt_mem_nhds hc)] with n hn hp he
  have ht : (1:ℝ) < q n := by exact_mod_cast hn
  rw [← log_lt_log_iff (by positivity) hp,log_rpow (zero_lt_one.trans ht)]
  exact (lt_div_iff₀ (log_pos ht)).mp he

theorem scale_tendsto (hq : Tendsto q atTop atTop)
    (h : Tendsto (fun n => log (X n) / log (q n)) atTop (𝓝 b))
    (hx : ∀ᶠ n in atTop, 0 < X n) (hb : 0 < b) :
    Tendsto X atTop atTop :=
  tendsto_atTop_mono'
    _ ((scale_lower hq h hx (half_lt_self hb)).mono fun _ hn => hn.le)
    ((tendsto_rpow_atTop (half_pos hb)).comp (tendsto_natCast_atTop_atTop.comp hq))

theorem large_of_scale (hq : Tendsto q atTop atTop)
    (h : logScale q H b) (hb : 0 < b) : Tendsto H atTop atTop := by
  have hp : ∀ᶠ n in atTop, 0 < (H n : ℝ) := by
    filter_upwards [h.eventually (lt_mem_nhds hb)] with n hn
    by_contra! he
    have hz := le_antisymm he (Nat.cast_nonneg _)
    simp only [hz,log_zero,zero_div,lt_self_iff_false] at hn
  exact (tendsto_natCast_atTop_iff (R:=ℝ)).mp (scale_tendsto hq h hp hb)

theorem scale_of_ratio (hq : Tendsto q atTop atTop)
    (h : Tendsto (fun n => log (X n) / log (q n)) atTop (𝓝 b))
    (hx : ∀ᶠ n in atTop, 0 < X n)
    (hr : Tendsto (fun n => Y n / X n) atTop (𝓝 A)) (ha : 0 < A) :
    Tendsto (fun n => log (Y n) / log (q n)) atTop (𝓝 b) := by
  have ht := (hr.log ha.ne').div_atTop
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hq))
  rw [← zero_add b]
  refine (ht.add h).congr' ?_
  filter_upwards [hr.eventually (lt_mem_nhds ha),hx] with n hn hp
  have hy := (div_pos_iff_of_pos_right hp).mp hn
  simp only [Function.comp_apply,log_div hy.ne' hp.ne',sub_div,sub_add_cancel]

theorem scale_flip (h : logScale H q (1/b)) (hb : 0 < b) :
    logScale q H b := by
  unfold logScale at *
  simpa only [one_div,inv_inv,inv_div] using h.inv₀ (one_div_pos.mpr hb).ne'

theorem side_ratio (ha : 0 < A) :
    Tendsto (fun n : ℕ => (⌊A*n⌋₊ : ℝ) / n) atTop (𝓝 A) :=
  (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop

theorem side_scale (hq : Tendsto q atTop atTop) (hb : logScale q id b) (ha : 0 < A) :
    logScale q (fun n => ⌊A*n⌋₊) b :=
  scale_of_ratio (X:=fun n => n) hq hb
    ((eventually_gt_atTop (0:ℕ)).mono fun _ hn => Nat.cast_pos.mpr hn)
    (side_ratio ha) ha

def radius (σ s : ℝ) (q : ℕ → ℕ) (n : ℕ) := s * q n / (n : ℝ)^σ

def length (σ s : ℝ) (q : ℕ → ℕ) (n : ℕ) := ⌊radius σ s q n⌋₊

theorem radius_pos (hq : Tendsto q atTop atTop) (hs : 0 < s) :
    ∀ᶠ n in atTop, 0 < radius σ s q n := by
  filter_upwards [hq.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hn hp
  unfold radius
  positivity

theorem radius_scale (hq : Tendsto q atTop atTop) (hb : logScale q id b) (hs : 0 < s) :
    Tendsto (fun n => log (radius σ s q n) / log (q n)) atTop (𝓝 (1-σ*b)) := by
  unfold logScale at hb
  have ht := (tendsto_const_nhds (x:=log s)).div_atTop
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hq))
  rw [← zero_add (1-σ*b)]
  refine (ht.add (tendsto_const_nhds.sub (hb.const_mul σ))).congr' ?_
  filter_upwards [hq.eventually (eventually_gt_atTop 1), eventually_gt_atTop 0] with n hn hp
  have hl := log_pos (by exact_mod_cast hn : (1:ℝ) < q n)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hp
  simp only [Function.comp_apply,id_eq,radius,log_div (by positivity : s * q n ≠ 0)
    (by positivity : (n:ℝ)^σ ≠ 0),log_mul hs.ne' (by positivity : (q n:ℝ) ≠ 0),
    log_rpow hn',sub_div,add_div,div_self hl.ne']
  ring

theorem radius_large (hq : Tendsto q atTop atTop) (hb : logScale q id b)
    (h : Admissible σ b) (hs : 0 < s) :
    Tendsto (radius σ s q) atTop atTop :=
  scale_tendsto hq (radius_scale hq hb hs) (radius_pos hq hs) h.cp

theorem length_scale (hq : Tendsto q atTop atTop) (hb : logScale q id b)
    (h : Admissible σ b) (hs : 0 < s) :
    logScale q (length σ s q) (1-σ*b) :=
  scale_of_ratio hq (radius_scale hq hb hs) (radius_pos hq hs)
    (tendsto_nat_floor_div_atTop.comp (radius_large hq hb h hs)) zero_lt_one

end BeyondBox.HyperTransfer
