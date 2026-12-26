module

public import BeyondBox.Avoid.Bands

/-!
# Both denominator exclusions hold on the same full-measure set of addresses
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

def narrow (n : ℕ) := F.band_event (dyad n) (4/(n:ℝ)^2)

def imprimitive (n : ℕ) := F.band_event (squares n) 1

theorem summable_bounds :
    Summable (fun n => volume.real (F.narrow n)) ∧
    Summable (fun n => volume.real (F.imprimitive n)) := by
  have hs := (Real.summable_one_div_nat_rpow.mpr
    (show (1:ℝ) < 3/2 by norm_num)).mul_left (32*F.factor)
  have ht : ∀ᶠ n : ℕ in atTop, volume.real (F.narrow n) ≤ 32*F.factor*(1/(n:ℝ)^(3/2:ℝ)) ∧
      volume.real (F.imprimitive n) ≤ 32*F.factor*(1/(n:ℝ)^(3/2:ℝ)) := by
    filter_upwards [eventually_ge_atTop 4,
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)).eventually
        (eventually_ge_atTop (F.step 0).P)] with n hn hh
    have hp : (4:ℝ) ≤ n := by exact_mod_cast hn
    have hn' : (0:ℝ) < n := by linarith
    have hf : 0 < F.factor := by unfold factor; have := scale_pos F.d; positivity
    have h₁ := F.band_cost hn hh (Subset.refl (dyad n))
      (show 1/(n:ℝ)^2 ≤ 4/(n:ℝ)^2 by gcongr; norm_num)
      (by rw [div_le_iff₀ (by positivity)]; nlinarith)
    have h₂ := F.band_cost hn hh (show squares n ⊆ dyad n from filter_subset _ _)
      (show 1/(n:ℝ)^2 ≤ 1 by rw [div_le_iff₀ (by positivity)]; nlinarith) le_rfl
    have he : 1/(n:ℝ)^(3/2:ℝ) = √n/(n:ℝ)^2 := by
      rw [show (3:ℝ)/2=↑(2:ℕ)-1/2 by norm_num,rpow_sub hn',rpow_natCast,← sqrt_eq_rpow]
      field_simp
    rw [he]
    have hc : (dyad n).card = 2^n := by
      rw [dyad,Nat.card_Ico,pow_succ]
      omega
    constructor
    · refine h₁.trans ?_
      rw [hc,Nat.cast_pow,Nat.cast_ofNat]
      field_simp
      norm_num
    refine h₂.trans ((mul_le_mul_of_nonneg_right (few_squares hn)
      (by positivity)).trans ?_)
    field_simp
    norm_num
  constructor
  · refine Summable.of_norm_bounded_eventually hs ?_
    rw [Nat.cofinite_eq_atTop]
    exact ht.mono fun _ h => by rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]; exact h.1
  refine Summable.of_norm_bounded_eventually hs ?_
  rw [Nat.cofinite_eq_atTop]
  exact ht.mono fun _ h => by rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]; exact h.2

theorem typical : ∀ᵐ x ∂volume, ∀ᶠ n : ℕ in atTop,
    x ∉ F.narrow n ∧ x ∉ F.imprimitive n := by
  filter_upwards [avoid (E:=F.narrow) (fun _ _ hx => hx.1) F.summable_bounds.1,
    avoid (E:=F.imprimitive) (fun _ _ hx => hx.1) F.summable_bounds.2] with x h₁ h₂
  exact h₁.and h₂

end Family

end Cantor

end Correlation

end BeyondBox.Pairs
