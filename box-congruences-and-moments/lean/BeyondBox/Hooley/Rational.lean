module

public import BeyondBox.Hooley.Scale
public import BeyondBox.Hooley.Restricted
public import BeyondBox.Thin.Scale

/-!
# Rational arcs and blocks of consecutive residues
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.Hooley

open Size

/-! ## Power savings for rational arcs in the full range -/

section

variable {X Q B D l s η δ C : ℝ}

theorem room (hB : 1 ≤ B) (hQ : 0 < Q) (hl : 0 ≤ l) (hD : 2 ≤ D)
    (h₁ : Q * D^2 ≤ B) (h₂ : D^2 ≤ Q*l) (h₃ : 4 * (2 + log B) ≤ D) :
    D ≤ 2*B*l ∧ (4 + 3*B/Q + Q*l) * (2 + log B) ≤ (2*B*l)/D := by
  have hD' : 0 < D := by linarith
  have hd : D ≤ D^2 := by nlinarith
  have hq : Q ≤ B := (le_trans (by simpa using mul_le_mul_of_nonneg_left (by linarith : 1 ≤ D^2) hQ.le) h₁)
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_right hq hl)
  have hp : 0 ≤ 4 + 3*B/Q + Q*l := by have := zero_lt_one.trans_le hB; positivity
  have h₅ : 3*B/Q * D^2 ≤ 3*B*l := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hQ]
    rw [mul_assoc _ l,mul_comm l]
    exact mul_le_mul_of_nonneg_left h₂ (by linarith)
  have h₆ : Q*l * D^2 ≤ B*l := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h₁ hl
  refine ⟨by linarith,?_⟩
  rw [le_div_iff₀ hD']
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hp) hD'.le
  linarith only [he,h₄,h₅,h₆]

theorem eventually_room (hs : 0 < s) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, let m := ⌊C*n⌋₊
      (1:ℝ) ≤ n ∧ (n:ℝ)^2 ≤ ((m^2:ℕ):ℝ) ∧
      2*((m^2:ℕ):ℝ) ≤ (n:ℝ)^4 ∧ 2 ≤ (n:ℝ)^s ∧
      4 * (2+log ((m^2:ℕ):ℝ)) ≤ (n:ℝ)^s := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have he := tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually (eventually_ge_atTop (2*C^2)),
    he.eventually (eventually_ge_atTop (1:ℝ)),
    he.eventually (Thin.absorb (c:=24) hs zero_lt_one)] with n hn hl h
  change 2*C^2 ≤ (n:ℝ) at hn
  change 1 ≤ log n at hl
  change 24 * log n ≤ 1 * exp (s * log n) at h
  have hn' : (1:ℝ) ≤ n := by nlinarith
  have hp := zero_lt_one.trans_le hn'
  have hc := zero_lt_one.trans_le hC
  let m := ⌊C*n⌋₊
  have hu : n ≤ m := Nat.le_floor (by simpa using mul_le_mul_of_nonneg_right hC hp.le)
  have hu' : (n:ℝ)^2 ≤ ((m^2:ℕ):ℝ) := by push_cast; gcongr
  have hm : (m:ℝ) ≤ C*n := Nat.floor_le (by positivity)
  have hb : 2*((m^2:ℕ):ℝ) ≤ (n:ℝ)^4 := by
    push_cast
    calc
      _ ≤ 2*(C*n)^2 := by gcongr
      _ = 2*C^2*(n:ℝ)^2 := by ring
      _ ≤ (n:ℝ)^2*(n:ℝ)^2 := by gcongr; nlinarith
      _ = _ := by ring
  have hh : 24 * log n ≤ (n:ℝ)^s := by rw [rpow_def_of_pos hp,mul_comm (log n) s]; simpa using h
  have hm' : 0 < ((m^2:ℕ):ℝ) := (sq_pos_of_pos hp).trans_le hu'
  have hw := log_le_log hm' (by linarith : ((m^2:ℕ):ℝ) ≤ (n:ℝ)^4)
  rw [log_pow] at hw
  norm_num only [Nat.cast_ofNat] at hw
  refine ⟨hn',hu',hb,by linarith,?_⟩
  change 4 * (2+log ((m^2:ℕ):ℝ)) ≤ (n:ℝ)^s
  linarith only [hh,hw,hl]

theorem denominator_room (hx : 1 ≤ X) (hq : Q ≤ X^(2-δ)) (hd : 2*s ≤ δ) :
    Q * (X^s)^2 ≤ X^2 := by
  have hp := zero_lt_one.trans_le hx
  refine (mul_le_mul_of_nonneg_right hq (sq_nonneg _)).trans ?_
  rw [← rpow_two (X^s),← rpow_mul hp.le,← rpow_add hp,← rpow_two X]
  exact rpow_le_rpow_of_exponent_le hx (by linarith)

theorem length_room (hx : 1 ≤ X) (hk : X^η ≤ Q*l) (he : 2*s ≤ η) :
    (X^s)^2 ≤ Q*l := by
  rw [← rpow_two,← rpow_mul (zero_lt_one.trans_le hx).le]
  exact (rpow_le_rpow_of_exponent_le hx (by linarith)).trans hk

end

/-! ## The uniform upper estimate for rational arcs -/

section

variable {η δ C : ℝ}

theorem side_sq (hC : 1 ≤ C) (n : ℕ) :
    ((⌊C*n⌋₊^2:ℕ):ℝ) ≤ C^2*(n:ℝ)^2 := by
  have hc := zero_lt_one.trans_le hC
  rw [Nat.cast_pow,← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _

theorem rational_arc (mean : Mean) (sieve : CKPS) (hη : 0 < η)
    (hδ : 0 < δ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℚ, (r.den:ℝ) ≤ (n:ℝ)^(2-δ) →
      ∀ u l : ℝ, 0 ≤ l → l ≤ 1 → (n:ℝ)^η ≤ r.den*l →
      ((chosen (Arc.inside r u l) ⌊C*n⌋₊).card:ℝ) ≤ K * (n:ℝ)^2 * l * loss n := by
  let s := min 1 (min (δ/2) (η/2))
  have hs : 0 < s := by unfold s; positivity
  have hd : 2*s ≤ δ := by
    linarith [show s ≤ δ/2 from (min_le_right _ _).trans (min_le_left _ _)]
  have he : 2*s ≤ η := by
    linarith [show s ≤ η/2 from (min_le_right _ _).trans (min_le_right _ _)]
  have hc := zero_lt_one.trans_le hC
  obtain ⟨K,hK,h⟩ := scaled_transfer mean sieve hs (min_le_left _ _)
  refine ⟨K * 2 * C^2,by positivity,?_⟩
  filter_upwards [eventually_room hs hC,tendsto_natCast_atTop_atTop.eventually h]
    with n hn ht r hq u l hl hu hk
  let m := ⌊C*n⌋₊
  let B := m^2
  obtain ⟨hn,hb,hB,hd',hl'⟩ := hn
  have hp : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have h₁ : 1 ≤ (B:ℝ) := (one_le_pow₀ hn (n:=2)).trans hb
  obtain ⟨hy,hE⟩ := room h₁ hp hl hd' ((denominator_room hn hq hd).trans hb)
    (length_room hn hk he) hl'
  have h₂ : 2*(B:ℝ)*l ≤ (n:ℝ)^4 := by
    exact (mul_le_of_le_one_right (by positivity) hu).trans hB
  have h₃ : (B:ℝ) ≤ (n:ℝ)^4 := by linarith only [h₁,hB]
  have hx := ht _ hy h₂ B h₃ _ (selected_nn r u l B)
    (fun _ hdd _ => (selected_progression r u hl hu B hdd).trans hE)
  refine (products_le r u l m).trans (hx.trans ?_)
  have hh : K*(2*(B:ℝ)*l) ≤ K*2*C^2*(n:ℝ)^2*l := by
    calc
      _ ≤ K*(2*(C^2*(n:ℝ)^2)*l) := by
        have hb' : (B:ℝ) ≤ C^2*(n:ℝ)^2 := side_sq hC n
        gcongr
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_right hh (loss_nonneg hn)

end

/-! ## B08 upper bound for consecutive targets -/

section

variable {η δ C : ℝ}

/-- Equation (upper), with repetitions retained even if the target block wraps many times. -/
theorem consecutive (mean : Mean) (sieve : CKPS)
    (hη : 0 < η) (hδ : 0 < δ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ q k : ℕ, ∀ a z : ℤ,
      0 < q → IsCoprime a (q:ℤ) → (q:ℝ) ≤ (n:ℝ)^(2-δ) → (n:ℝ)^η ≤ k →
      Targets.block a z q ⌊C*n⌋₊ ⌊C*n⌋₊ k ≤ K * (n:ℝ)^2 * ((k:ℝ)/q) * loss n := by
  obtain ⟨K,hK,h⟩ := rational_arc mean sieve hη hδ hC
  refine ⟨max K (2*C^2),lt_of_lt_of_le hK (le_max_left _ _),?_⟩
  filter_upwards [h,tendsto_natCast_atTop_atTop.eventually large_loss]
    with n hn hl q k a z hq ha hr hk
  obtain ⟨r,rfl,rfl⟩ := as_rat hq ha
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr hq
  have hL : 1 ≤ loss n := hl.1
  have hL' := zero_lt_one.trans_le hL
  rcases le_total k r.den with h₁|h₁
  · rw [short_block _ _ _ h₁]
    have hv : (k:ℝ)/r.den ≤ 1 := (div_le_one hp).mpr (Nat.cast_le.mpr h₁)
    have hb : (n:ℝ)^η ≤ r.den*((k:ℝ)/r.den) := by rw [mul_div_cancel₀ _ hp.ne']; exact hk
    refine (hn r hr (Targets.startAt r z) _ (by positivity) hv hb).trans ?_
    gcongr
    exact le_max_left _ _
  refine (long_block _ _ _ h₁).trans ?_
  have hu := side_sq hC n
  rw [Nat.cast_pow] at hu
  calc
    _ ≤ C^2*(n:ℝ)^2 * (2*((k:ℝ)/r.den)) := by gcongr
    _ = (2*C^2) * (n:ℝ)^2 * ((k:ℝ)/r.den) * 1 := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end

end BeyondBox.Hooley
