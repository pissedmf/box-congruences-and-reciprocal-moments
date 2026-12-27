module

public import BeyondBox.CubicFourier.Model
public import BeyondBox.SquareSieve.Count

/-!
# D05 uniform congruence count in the residue interface of the final sieve
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open Filter SquareSieve

/-- One common family of constants for all the progressions. The support, the
three primes and the actual residue in the prescribed class remain quantified. -/
structure Family (hard : Bool) (S : Samples) (w : Weight) (κ l c : ℝ) : Prop where
  lower : 5 / 4 < κ
  upper : κ < 25 / 16
  positive : 0 < l
  small : l < 1 / 100
  square : hard = true → 3 / 2 < κ ∧ 5 * l < 25 / 8 - 2 * κ
  period : hard = false → 2 * l ≤ 3 - 2 * κ
  models : ∃ M : ℝ, ∃ d : ℕ, 0 < M ∧ ∀ᶠ H : ℝ in atTop, ∀ p q r : ℕ,
    ∀ hp : BoxPrime H (7 / 16) p, ∀ hq : BoxPrime H (3 / 8) q,
    ∀ hr : BoxPrime H (κ - 13 / 16) r, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ H ^ l →
    m.Coprime (p * q * r) → ∀ z : Residue m,
    Nonempty (@Model hard (ℤ × ℤ) _ p q r ⟨hp.1⟩ ⟨hq.1⟩ ⟨hr.1⟩ H (p * q * r : ℕ)
      m κ l c M (row S w H (p * q * r) m z) d)

abbrev SquareFamily := Family true
abbrev PeriodFamily := Family false

theorem in_band {n : ℕ} {H a : ℝ} (hH : 1 ≤ H) (hs : 5 ≤ low H)
    (ha : 3 / 8 ≤ a) (hb : a ≤ 3 / 4) (hn : BoxPrime H a n) :
    Grid.InBand H n := by
  have hl := (Real.rpow_le_rpow_of_exponent_le hH ha).trans hn.2.2.1
  exact ⟨by exact_mod_cast hs.trans hl, hl, hn.2.2.2.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH hb) (by norm_num))⟩

variable {S : Samples} {w : Weight} {κ l c : ℝ}

theorem Family.estimate {hard : Bool} (h : Family hard S w κ l c) : ClassEstimate S w κ l c := by
  obtain ⟨M,d,hM,hmodel⟩ := h.models
  refine ⟨rate M d,l,rate_pos d hM,h.positive,?_⟩
  have hlo : ∀ᶠ H : ℝ in atTop, 5 ≤ low H :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).eventually_ge_atTop 5
  filter_upwards [hmodel, hlo, eventually_ge_atTop (1 : ℝ)] with H hm hs hH
  intro Q hQ m hm0 hm' hcop z
  have h0 : 0 < H := by linarith
  obtain ⟨hq₁,hq₂⟩ := hQ.bounds h0
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hq₁
  obtain ⟨p,q,r,hp,hq,hr,rfl⟩ := hQ
  let _ : Fact p.Prime := ⟨hp.1⟩
  let _ : Fact q.Prime := ⟨hq.1⟩
  let _ : Fact r.Prime := ⟨hr.1⟩
  obtain ⟨P⟩ := hm p q r hp hq hr m hm0 hm' hcop z
  exact model_bound P hH (by exact_mod_cast hm0) hm' hQ0 hq₂ hcop
    (in_band hH hs (by norm_num) (by norm_num) hp)
    (in_band hH hs (by norm_num) (by norm_num) hq)
    (in_band hH hs (by linarith [h.lower]) (by linarith [h.upper]) hr)
    hr.2.2.1 hr.2.2.2 h.positive h.small h.square h.period

theorem residue_count (h : SquareFamily S w κ l c) : ClassEstimate S w κ l c :=
  h.estimate

theorem simple_count (h : PeriodFamily S w κ l c) : ClassEstimate S w κ l c :=
  h.estimate

end BeyondBox.CubicFourier
