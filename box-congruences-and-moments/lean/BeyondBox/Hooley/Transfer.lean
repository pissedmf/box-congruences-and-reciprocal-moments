module

public import BeyondBox.Hooley.Harmonic

/-!
# Two published inputs and transfer to a weighted set
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.Hooley

open Size

/-- The loss in B08. -/
def loss (X : ℝ) := (log (log (10*X))) ^ (5/2 : ℝ)

/-- De la Bretèche–Tenenbaum, Acta Arith. 219 (2025), mean value theorem.
The harmless 10 inside the logarithm permits inclusion of the small integers. -/
def Mean : Prop := ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, 1 ≤ k →
  ∑ n ∈ segmentN k, delta n ≤ k * (D * loss k)

/-- Chan–Koymans–Pagano–Sofos, J. Number Theory 273 (2025), Theorem 1.9,
with density 1/d, no relative error, and the two exponents equal.
The finite form uses the uniformity in the constants from Definition 1.6. -/
def CKPS : Prop :=
  ∀ f : ℕ → ℝ, Admissible f → ∀ a ξ : ℝ, 1 ≤ a → 0 < ξ → ξ < 1 →
  ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ B : ℕ, (B:ℝ) ≤ Y^a →
  ∀ χ : ℕ → ℝ, (∀ i, 0 ≤ χ i) →
  (∀ d : ℕ, 0 < d → (d:ℝ) ≤ Y^ξ →
    |(∑ w ∈ segmentN B, if d ∣ w then χ w else 0) - Y/d| ≤ Y^(1-ξ)) →
  (∑ w ∈ segmentN B, χ w * f w) ≤
    C * Y * (density ⌊Y⌋₊ * ∑ w ∈ segmentN ⌊Y⌋₊, f w / w)

variable {X Y a ξ : ℝ}

theorem loss_nonneg (hx : 1 ≤ X) : 0 ≤ loss X := by
  have h : 1 ≤ log (10*X) := (le_log_iff_exp_le (by linarith)).mpr
    (by linarith [exp_one_lt_d9])
  exact Real.rpow_nonneg (log_nonneg h) _

theorem loss_mono (hx : 1 ≤ X) (hy : X ≤ Y) : loss X ≤ loss Y := by
  have h : 1 ≤ log (10*X) := (le_log_iff_exp_le (by linarith)).mpr
    (by linarith [exp_one_lt_d9])
  unfold loss
  have h' := log_nonneg h
  have h'' := zero_lt_one.trans_le h
  have hx' := zero_lt_one.trans_le hx
  gcongr

theorem large_loss :
    ∀ᶠ X : ℝ in atTop, 1 ≤ loss X ∧ loss (X^4) ≤ (2:ℝ)^(5/2:ℝ) * loss X := by
  have ht : Tendsto (fun X : ℝ => log (log (10*X))) atTop atTop :=
    tendsto_log_atTop.comp <| tendsto_log_atTop.comp <|
      tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 10)
  filter_upwards [ht.eventually (eventually_ge_atTop (4:ℝ)),eventually_ge_atTop (1:ℝ)]
    with X hh hx
  change 4 ≤ log (log (10*X)) at hh
  have hx' := zero_lt_one.trans_le hx
  have hp : 0 < log (10*X) := log_pos (by linarith)
  have hq : 1 ≤ log (10*X^4) := (le_log_iff_exp_le (by positivity)).mpr
    (by linarith [one_le_pow₀ hx (n:=4),exp_one_lt_d9])
  unfold loss
  refine ⟨one_le_rpow (by linarith) (by norm_num),?_⟩
  rw [← mul_rpow (by norm_num) (by linarith)]
  refine rpow_le_rpow (log_nonneg hq) ?_ (by norm_num)
  have he : 10*X^4 ≤ (10*X)^4 := by
    rw [mul_pow]; gcongr; norm_num
  have hu := log_le_log (by positivity) he
  rw [log_pow] at hu
  norm_num at hu
  have hv := log_le_log (zero_lt_one.trans_le hq) hu
  rw [log_mul (by norm_num) hp.ne'] at hv
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

theorem transfer (mean : Mean) (sieve : CKPS) (ha : 1 ≤ a) (hξ : 0 < ξ) (hs : ξ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ B : ℕ, (B:ℝ) ≤ Y^a →
    ∀ χ : ℕ → ℝ, (∀ i, 0 ≤ χ i) →
    (∀ d : ℕ, 0 < d → (d:ℝ) ≤ Y^ξ →
      |(∑ w ∈ segmentN B, if d ∣ w then χ w else 0) - Y/d| ≤ Y^(1-ξ)) →
    (∑ w ∈ segmentN B, χ w * delta w) ≤ K * Y * loss Y := by
  obtain ⟨D,hD,hf⟩ := mean
  obtain ⟨C,hC,hsieve⟩ := sieve _ delta_admissible a ξ ha hξ hs
  refine ⟨C*D,by positivity,?_⟩
  intro Y hy B hb χ hχ hl
  have hp : 1 ≤ Y := by linarith
  have hc := mul_nonneg hD.le (loss_nonneg hp)
  refine (hsieve Y hy B hb χ hχ hl).trans ?_
  rw [show C*D*Y*loss Y = C*Y*(D*loss Y) by ring]
  refine mul_le_mul_of_nonneg_left (harmonic_comparison hc ?_) (by positivity)
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl|hk'
  · simp [segmentN]
  refine (hf k hk').trans ?_
  have he := (Nat.cast_le.mpr hk).trans (Nat.floor_le (by linarith : 0 ≤ Y))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (loss_mono (by exact_mod_cast hk') he) hD.le)
    (Nat.cast_nonneg _)

end BeyondBox.Hooley
