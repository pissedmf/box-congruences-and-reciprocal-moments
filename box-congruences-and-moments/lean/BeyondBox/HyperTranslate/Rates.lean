module

public import BeyondBox.HyperTranslate.Growth
public import BeyondBox.HyperCompletion.Loss

/-!
# Calculus of logarithmic exponents at a varying modulus
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.HyperTranslate

open HyperCompletion
open scoped Topology

/-- A positive witness with a prescribed logarithmic exponent. -/
structure Rate (q : ℕ → ℕ) (f : ℕ → ℝ) (r : ℝ) : Prop where
  going : Tendsto q atTop atTop
  pos : ∀ᶠ n in atTop, 0 < f n
  exponent : Tendsto (fun n => log (f n) / log (q n)) atTop (𝓝 r)

variable {q H : ℕ → ℕ} {f g : ℕ → ℝ} {r s C : ℝ}

theorem Rate.relabel (h : Rate q f r) (he : r = s) : Rate q f s :=
  he ▸ h

theorem rate_nat (hq : Tendsto q atTop atTop) (hh : logScale q H r) (hr : 0 < r) :
    Rate q (fun n => (H n:ℝ)) r :=
  ⟨hq, ((hh.grow hq hr).eventually (eventually_gt_atTop 0)).mono
    fun _ hn => Nat.cast_pos.mpr hn, hh⟩

theorem rate_base (hq : Tendsto q atTop atTop) : Rate q (fun n => (q n:ℝ)) 1 := by
  refine ⟨hq, (hq.eventually (eventually_gt_atTop 0)).mono
    (fun n hn => Nat.cast_pos.mpr hn), tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hq.eventually (eventually_gt_atTop 1)] with n hn
  exact (div_self (log_pos (show 1 < (q n:ℝ) by exact_mod_cast hn)).ne').symm

theorem rate_const (hq : Tendsto q atTop atTop) (h : 0 < C) : Rate q (fun _ => C) 0 :=
  ⟨hq, Eventually.of_forall (fun _ => h),
    tendsto_const_nhds.div_atTop
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hq))⟩

theorem Rate.mul (hf : Rate q f r) (hg : Rate q g s) :
    Rate q (fun n => f n * g n) (r+s) := by
  refine ⟨hf.going, (hf.pos.and hg.pos).mono (fun _ hp => mul_pos hp.1 hp.2),
    (hf.exponent.add hg.exponent).congr' ?_⟩
  filter_upwards [hf.pos,hg.pos] with n h₁ h₂
  rw [log_mul h₁.ne' h₂.ne', add_div]

theorem Rate.div (hf : Rate q f r) (hg : Rate q g s) :
    Rate q (fun n => f n / g n) (r-s) := by
  refine ⟨hf.going, (hf.pos.and hg.pos).mono (fun _ hp => div_pos hp.1 hp.2),
    (hf.exponent.sub hg.exponent).congr' ?_⟩
  filter_upwards [hf.pos,hg.pos] with n h₁ h₂
  rw [log_div h₁.ne' h₂.ne', sub_div]

theorem Rate.pow (hf : Rate q f r) (k : ℕ) : Rate q (fun n => f n ^ k) (k*r) := by
  refine ⟨hf.going, hf.pos.mono (fun _ hp => pow_pos hp k),
    (hf.exponent.const_mul (k:ℝ)).congr ?_⟩
  intro n
  simp only [log_pow, mul_div_assoc]

theorem Rate.realPow (hf : Rate q f r) (k : ℝ) : Rate q (fun n => f n ^ k) (k*r) := by
  refine ⟨hf.going, hf.pos.mono (fun _ hp => rpow_pos_of_pos hp k),
    (hf.exponent.const_mul k).congr' ?_⟩
  filter_upwards [hf.pos] with n hp
  rw [log_rpow hp, mul_div_assoc]

theorem Rate.sqrt (hf : Rate q f r) : Rate q (fun n => √(f n)) ((1/2)*r) := by
  simpa only [Real.sqrt_eq_rpow] using hf.realPow (1/2)

theorem Rate.lt_power (hf : Rate q f r) (h : r < s) :
    ∀ᶠ n in atTop, f n < (q n:ℝ)^s := by
  filter_upwards [hf.pos,hf.going.eventually (eventually_gt_atTop 1),
    hf.exponent.eventually (gt_mem_nhds h)] with n hp hq hn
  have hv : (1:ℝ) < q n := by exact_mod_cast hq
  rw [← log_lt_log_iff hp (by positivity), log_rpow (by positivity)]
  exact (div_lt_iff₀ (log_pos hv)).mp hn

theorem Rate.power_lt (hf : Rate q f r) (h : s < r) :
    ∀ᶠ n in atTop, (q n:ℝ)^s < f n := by
  filter_upwards [hf.pos,hf.going.eventually (eventually_gt_atTop 1),
    hf.exponent.eventually (lt_mem_nhds h)] with n hp hq hn
  have hv : (1:ℝ) < q n := by exact_mod_cast hq
  rw [← log_lt_log_iff (by positivity) hp, log_rpow (by positivity)]
  exact (lt_div_iff₀ (log_pos hv)).mp hn

theorem Rate.smaller (hf : Rate q f r) (hg : Rate q g s) (h : r < s) :
    ∀ᶠ n in atTop, f n < g n := by
  obtain ⟨a,hra,has⟩ := exists_between h
  exact ((hf.lt_power hra).and (hg.power_lt has)).mono fun _ hm => hm.1.trans hm.2

theorem Rate.add (hf : Rate q f r) (hg : Rate q g s) :
    Rate q (fun n => f n + g n) (max r s) := by
  refine ⟨hf.going, (hf.pos.and hg.pos).mono (fun _ hp => add_pos hp.1 hp.2),
    tendsto_order.2 ⟨?_,?_⟩⟩
  · intro b hb
    have hq := hf.going.eventually (eventually_gt_atTop 1)
    have ht := (hf.exponent.max hg.exponent).eventually (lt_mem_nhds hb)
    filter_upwards [hf.pos,hg.pos,hq,ht] with n hp hp' hq' hn
    have h₀ := (log_pos (show 1 < (q n:ℝ) by exact_mod_cast hq')).le
    exact hn.trans_le (max_le
      (div_le_div_of_nonneg_right (log_le_log hp (le_add_of_nonneg_right hp'.le)) h₀)
      (div_le_div_of_nonneg_right (log_le_log hp' (le_add_of_nonneg_left hp.le)) h₀))
  · intro b hb
    have h₂ := rate_const hf.going (show (0:ℝ) < 2 by norm_num)
    have ht := (h₂.mul hf).exponent.eventually
      (gt_mem_nhds (show 0+r < b by simpa using (max_lt_iff.mp hb).1))
    have ht' := (h₂.mul hg).exponent.eventually
      (gt_mem_nhds (show 0+s < b by simpa using (max_lt_iff.mp hb).2))
    filter_upwards [hf.pos,hg.pos,hf.going.eventually (eventually_gt_atTop 1),ht,ht']
      with n hp hp' hq hn hn'
    have h₀ := (log_pos (show 1 < (q n:ℝ) by exact_mod_cast hq)).le
    rcases le_total (f n) (g n) with h|h
    · exact lt_of_le_of_lt (div_le_div_of_nonneg_right (log_le_log (add_pos hp hp')
        (show f n+g n ≤ 2*g n by linarith)) h₀) hn'
    · exact lt_of_le_of_lt (div_le_div_of_nonneg_right (log_le_log (add_pos hp hp')
        (show f n+g n ≤ 2*f n by linarith)) h₀) hn

theorem rate_loss {L : ℕ → ℝ} (h : Subpower L) (hq : Tendsto q atTop atTop) :
    Rate q (fun n => L (q n)) 0 := by
  have pos := hq.eventually (eventually_ge_atTop 1)
  refine ⟨hq, pos.mono (fun n hn => h.pos hn), tendsto_order.2 ⟨?_,?_⟩⟩
  · intro b hb
    filter_upwards [pos] with n hn
    exact hb.trans_le (div_nonneg (log_nonneg (h.1 _ hn))
      (log_nonneg (by exact_mod_cast hn)))
  · intro b hb
    obtain ⟨D,hD,hD'⟩ := h.2 (b/2) (half_pos hb)
    have ht := ((rate_const hq hD).mul ((rate_base hq).realPow (b/2))).exponent.eventually
      (gt_mem_nhds (show 0+b/2*1 < b by linarith))
    filter_upwards [pos,ht] with n hn ht'
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_right (log_le_log (h.pos hn) (hD' _ hn))
        (log_nonneg (by exact_mod_cast hn))) ht'

/-- Upper bounds of order `q^(r+o(1))` with unit leading constant after any
strictly positive loss. -/
def AtMost (q : ℕ → ℕ) (f : ℕ → ℝ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, f n ≤ (q n:ℝ)^(r+ε)

theorem Rate.bound (hf : Rate q f r) (h : ∀ᶠ n in atTop, g n ≤ f n) (hrs : r ≤ s) :
    AtMost q g s := by
  intro ε hε
  exact (h.and (hf.lt_power (show r < s+ε by linarith))).mono fun _ hn =>
    hn.1.trans hn.2.le

end BeyondBox.HyperTranslate
