module

public import BeyondBox.PellGaps.Primes
public import BeyondBox.PellGaps.Minimize

/-!
# Prime products and the double logarithm of the multiplicity
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

open Real Filter
open scoped Topology

theorem logTwo_lower {N k : ℕ} {E : ℝ} (hk : 0 < k) (he : 1 < E)
    (h : E^k ≤ (N : ℝ)^2) :
    log k + log (log E / 2) ≤ logTwo N := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he' := log_pos he
  have he₀ := zero_lt_one.trans he
  have hv := log_le_log (pow_pos he₀ k) h
  rw [log_pow, log_pow, Nat.cast_ofNat] at hv
  rw [← log_mul hk'.ne' (by positivity)]
  exact log_le_log (by positivity) (by linarith)

theorem logTwo_upper {N k : ℕ} {E a : ℝ} (hN : 2 ≤ N) (hk : 0 < k)
    (he : 1 < E) (ha : 1 ≤ a) (h : (N : ℝ)^2 ≤ a * E^(2*k)) :
    logTwo N ≤ log k + log (log a + log E) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  have ha' := log_nonneg ha
  have he' := log_pos he
  have he₀ := zero_lt_one.trans he
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from hN)
  have hv := log_le_log (sq_pos_of_pos (by linarith : (0 : ℝ) < N)) h
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at hv
  push_cast at hv
  rw [← log_mul (by positivity) (by positivity)]
  exact log_le_log (log_pos hn) (by nlinarith)

theorem number_ge {x : ℕ} (hx : 0 < primeCount x) :
    2 ^ (2 ^ (primeCount x - 1)) ≤ number x := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  rw [hn, Nat.succ_sub_one, pow_succ]
  have := Nat.one_le_pow n 2 (by decide)
  omega

theorem logTwo_count {R x : ℕ} (hx : 0 < primeCount x) (hR : number x ≤ R) :
    (primeCount x - (1 : ℝ)) * log 2 + log (log 2) ≤ logTwo R := by
  have hh : (2 : ℝ)^(2^(primeCount x - 1)) ≤ R := by exact_mod_cast (number_ge hx).trans hR
  have hv := log_le_log (by positivity) hh
  rw [log_pow, Nat.cast_pow, Nat.cast_ofNat] at hv
  have htwo : 0 < log 2 := log_pos (by norm_num)
  have h := log_le_log (by positivity) hv
  rw [log_mul (by positivity) htwo.ne', log_pow, Nat.cast_sub hx, Nat.cast_one] at h
  exact h

theorem eventual_log_count {η : ℝ} (hη : η < 1) :
    ∀ᶠ x : ℕ in atTop, ∀ R : ℕ, number x ≤ R → η * primeCount x * log 2 ≤ logTwo R := by
  have htwo : 0 < log 2 := log_pos (by norm_num)
  have hpos : 0 < (1-η) * log 2 := mul_pos (sub_pos.mpr hη) htwo
  have ht : Tendsto (fun x ↦ (primeCount x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp primeCount_tendsto
  filter_upwards [ht.eventually (eventually_ge_atTop ((log 2 - log (log 2)) / ((1-η)*log 2))),
    primeCount_tendsto.eventually (eventually_gt_atTop 0)] with x hx hx' R hR
  have hb := (div_le_iff₀ hpos).mp hx
  exact le_trans (by linarith) (logTwo_count hx' hR)

theorem eventual_stage_range {b : ℕ} (hb : Odd b) {η : ℝ} (hη : 0 < η) (hη' : η < 1)
    (G : Model) :
    ∀ᶠ x : ℕ in atTop, ∀ N M : ℕ, ∀ ρ : ℝ, ρ ≤ 1 / 4 →
      Block (G.q (stage b x)) ρ M N →
        η * logTwo N ≤ x ∧ η * log x ≤ log (logTwo N) := by
  have hlow := (shifted_stage hb.pos (log (log G.P.E / 2))).eventually_const_lt hη'
  have hupp := (shifted_stage hb.pos (log (log (8 * G.a) + log G.P.E))).eventually_lt_const
    (one_lt_inv₀ hη |>.mpr hη')
  have ht : Tendsto (fun x : ℕ ↦ log x) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlow,hupp,eventually_gt_atTop 0,ht.eventually
    (eventually_ge_atTop (-log η / (1-η)))] with x hl hu hx hlog N M ρ hρ B
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have ha : (1 : ℝ) ≤ 8 * G.a := by
    have ha' : (1 : ℝ) ≤ G.a := by exact_mod_cast (show 1 ≤ G.a from G.ha)
    linarith
  have hk := stage_odd hb x
  obtain ⟨h₁,h₂⟩ := G.index_bounds hk hρ B
  have hlo := logTwo_lower hk.pos G.P.one_lt_E h₁
  have hup := logTwo_upper B.valid hk.pos G.P.one_lt_E ha h₂
  have hb' : η * x < logTwo N := ((lt_div_iff₀ hx').mp hl).trans_le hlo
  have ht' := log_le_log (mul_pos hη hx') hb'.le
  rw [log_mul hη.ne' hx'.ne'] at ht'
  constructor
  · have hmul := mul_lt_mul_of_pos_left ((div_lt_iff₀ hx').mp hu) hη
    rw [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul] at hmul
    exact (mul_le_mul_of_nonneg_left hup hη.le).trans hmul.le
  · linarith [(div_le_iff₀ (sub_pos.mpr hη')).mp hlog]

end BeyondBox.PellGaps
