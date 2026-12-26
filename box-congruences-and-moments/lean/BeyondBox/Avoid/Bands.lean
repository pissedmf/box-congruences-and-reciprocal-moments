module

public import BeyondBox.Avoid.Squares

/-!
# Summable error estimates on dyadic bands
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

theorem avoid {E : ℕ → Set ℝ} (he : ∀ n, E n ⊆ unit)
    (hs : Summable (fun n => volume.real (E n))) :
    ∀ᵐ x ∂volume, ∀ᶠ n : ℕ in atTop, x ∉ E n := by
  apply ae_eventually_notMem
  have ht := ENNReal.ofReal_tsum_of_nonneg (f:=fun n => volume.real (E n))
    (fun _ => measureReal_nonneg) hs
  simp only [Measure.real_def,ENNReal.ofReal_toReal (finite (he _))] at ht
  rw [← ht]
  exact ENNReal.ofReal_ne_top

theorem band_logs (hn : 4 ≤ n) (h : b ∈ dyad n) :
    2 ≤ (b:ℝ) ∧ n ≤ (b:ℝ) ∧ (n:ℝ)/2 ≤ log b ∧ √(log b) ≤ 2*√n := by
  obtain ⟨hl,hu⟩ := dyadic h
  have hi : 2 ≤ (b:ℝ) := le_trans (by exact le_self_pow₀ (by norm_num) (by omega)) hl
  have hb : 0 < (b:ℝ) := by linarith
  have hv := log_le_log (by positivity) hl
  have ht := log_le_log hb hu.le
  rw [log_pow] at hv ht
  rw [Nat.cast_succ] at ht
  have hp : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  refine ⟨hi,?_,by nlinarith [log_two_gt_d9],?_⟩
  · exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le.trans (mem_Ico.mp h).1
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,sq_sqrt (log_nonneg (by linarith)),sq_sqrt (by positivity)]
  nlinarith [log_two_lt_d9]

namespace Family

variable (F : Family)

def band_event (T : Finset ℕ) (c : ℝ) :=
  {x ∈ unit | ∃ b ∈ T, closeTo b (c/(b:ℝ)^2) (F.value x)}

def factor := 4000000*scale F.d^4

theorem band_cost {T : Finset ℕ} (hn : 4 ≤ n) (h₀ : (F.step 0).P ≤ 2^n)
    (ht : T ⊆ dyad n) (hc : 1/(n:ℝ)^2 ≤ t) (hu : t ≤ 1) :
    volume.real (F.band_event T t) ≤ T.card*(F.factor*√n*t/(2:ℝ)^n) := by
  refine cost T (fun b => F.approximations b (t/(b:ℝ)^2)) (fun _ h => h.1) ?_ ?_
  · rintro x ⟨hx,b,hb,ha⟩
    exact ⟨b,hb,hx,ha⟩
  intro b hb
  have h := ht hb
  obtain ⟨h₁,h₂,_,h₃⟩ := band_logs hn h
  have hn' : 0 < n := by omega
  have hp : 0 < (b:ℝ) := by linarith
  have hP := (h₀.trans (mem_Ico.mp h).1).trans (Nat.le_self_pow (by decide : 4 ≠ 0) b)
  have hw : (b:ℝ)^2*(t/(b:ℝ)^2) ≤ 1 := by rwa [mul_div_cancel₀ _ (by positivity)]
  have hl : 1/(b:ℝ)^4 ≤ t/(b:ℝ)^2 := by
    have he := le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ 2)) hc
    field_simp at he ⊢
    exact he
  have hz := F.window hP h₁ hw hl
  refine (measureReal_mono (Set.inter_subset_right) (finite F.sub_unit)).trans (hz.trans ?_)
  have hs := scale_pos F.d
  have hq : 0 < t := lt_of_lt_of_le (by positivity) hc
  rw [show 2000000*scale F.d^4*√(log b)*b*(t/(b:ℝ)^2) =
    2000000*scale F.d^4*√(log b)*t/b by field_simp]
  refine div_le_div₀ (by unfold factor; positivity) ?_ (by positivity) (dyadic h).1
  unfold factor
  linarith [mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ scale F.d^4*t)]

end Family

end Cantor

end Correlation

end BeyondBox.Pairs
