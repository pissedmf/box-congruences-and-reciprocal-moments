module

public import BeyondBox.HyperTranslate.Interface

/-!
# Changing side lengths at a fixed logarithmic scale
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.HyperTranslate

open scoped Topology

variable {q H U : ℕ → ℕ} {b t A : ℝ}

theorem logScale.grow (h : logScale q H b) (hq : Tendsto q atTop atTop) (hb : 0 < b) :
    Tendsto H atTop atTop := by
  have hg := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hq)
  have hh : Tendsto (fun n => log (H n)) atTop atTop := by
    refine (Tendsto.pos_mul_atTop hb h hg).congr' ?_
    filter_upwards [hg.eventually (eventually_gt_atTop 0)] with n hn
    exact div_mul_cancel₀ _ (ne_of_gt hn)
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine (tendsto_exp_atTop.comp hh).congr' ?_
  filter_upwards [hh.eventually (eventually_gt_atTop 0)] with n hn
  exact exp_log (lt_trans zero_lt_one ((log_pos_iff (Nat.cast_nonneg _)).mp hn))

theorem logScale.lt (h : logScale q H b) (hq : Tendsto q atTop atTop) (hb : b < 1) :
    ∀ᶠ n in atTop, H n < q n := by
  unfold logScale at h
  filter_upwards [h.eventually (gt_mem_nhds hb), hq.eventually (eventually_gt_atTop 1)] with n hn hnq
  have hp : (1:ℝ) < q n := by exact_mod_cast hnq
  have hl := (div_lt_one (log_pos hp)).mp hn
  by_contra! he
  exact hl.not_ge (log_le_log (by positivity) (by exact_mod_cast he))

theorem logScale.ratio (h : logScale q H b) (hq : Tendsto q atTop atTop) (hA : 0 < A)
    (hu : Tendsto (fun n => (U n:ℝ)/H n) atTop (𝓝 A)) : logScale q U b := by
  have hg := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hq)
  have hh := (hu.log hA.ne').div_atTop hg
  unfold logScale at *
  rw [← zero_add b]
  refine (hh.add h).congr' ?_
  filter_upwards [hu.eventually (lt_mem_nhds hA)] with n hn
  have hm : (U n:ℝ) ≠ 0 := fun he => by simp [he] at hn
  have hm' : (H n:ℝ) ≠ 0 := fun he => by simp [he] at hn
  change log ((U n:ℝ)/H n) / log (q n) + log (H n) / log (q n) = _
  rw [log_div hm hm', sub_div, sub_add_cancel]

def shiftLen (grow : Bool) (H d : ℕ) : ℕ :=
  if grow then H+d else H-d

def stepSize (t : ℝ) (H : ℕ) : ℕ := ⌊t*H⌋₊

theorem stepSize_le (ht : 0 ≤ t) (H : ℕ) : (stepSize t H : ℝ) ≤ t*H :=
  Nat.floor_le (by positivity)

theorem stepSize_bound (ht : 0 ≤ t) (ht' : t ≤ 1) (H : ℕ) : stepSize t H ≤ H := by
  exact_mod_cast (stepSize_le ht H).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) ht')

theorem shift_ratio (grow : Bool) (ht : 0 < t) (ht' : t < 1) (hH : Tendsto H atTop atTop) :
    ∃ A : ℝ, 0 < A ∧ Tendsto (fun n => (shiftLen grow (H n) (stepSize t (H n)) : ℝ)/H n)
      atTop (𝓝 A) := by
  have hht : Tendsto (fun n => t * (H n:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop ht ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hH)
  have hd : Tendsto (fun n => (stepSize t (H n) : ℝ)/H n) atTop (𝓝 t) := by
    have hg := (tendsto_nat_floor_div_atTop.comp hht).mul_const t
    rw [one_mul] at hg
    refine hg.congr ?_
    intro n
    change (stepSize t (H n):ℝ) / (t * (H n:ℝ)) * t = _
    rw [mul_comm t, ← div_div, div_mul_cancel₀ _ ht.ne']
  cases grow
  · refine ⟨1-t, sub_pos.mpr ht', (tendsto_const_nhds.sub hd).congr' ?_⟩
    filter_upwards [hH.eventually (eventually_gt_atTop 0)] with n hn
    simp only [shiftLen, Bool.false_eq_true, ↓reduceIte, Nat.cast_sub (stepSize_bound ht.le ht'.le _),
      sub_div, div_self (by positivity : (H n:ℝ) ≠ 0)]
  · refine ⟨1+t, by positivity, (tendsto_const_nhds.add hd).congr' ?_⟩
    filter_upwards [hH.eventually (eventually_gt_atTop 0)] with n hn
    simp only [shiftLen, ↓reduceIte, Nat.cast_add, add_div,
      div_self (by positivity : (H n:ℝ) ≠ 0)]

end BeyondBox.HyperTranslate
