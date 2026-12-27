module

public import BeyondBox.CommonFrequency.Cover

/-!
# The powers 7, 17 and 28 with explicit slack factors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {P E S C : ℝ} {q H : ℕ}

theorem fixed_exponent (hP : 0 < P) (hS : 0 < S) (hc : 0 < C) (he : C ≤ E)
    (hq : (q:ℝ)=P^31) (hB : 2*C ≤ P^7/S^3) :
    C^2*q/(P^7/S^3-C)^2 ≤ 4*E^2*P^17*S^6 := by
  have he' := hc.trans_le he
  have hp : 0 < P^7/S^3-C := by linarith
  have h : C/(P^7/S^3-C) ≤ 2*E/(P^7/S^3) := by
    rw [div_le_div_iff₀ hp (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ P^7/S^3 by positivity),
      mul_le_mul_of_nonneg_left hB he'.le]
  calc
    _ = (C/(P^7/S^3-C))^2*q := by rw [div_pow]; ring
    _ ≤ (2*E/(P^7/S^3))^2*q :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2) (Nat.cast_nonneg _)
    _ = _ := by rw [hq]; field_simp; ring

theorem cover_exponent (hP : 0 < P) (hS : 0 < S) (hc : 0 < C) (he : C ≤ E)
    (hq : (q:ℝ)=P^31) (hB : 2*C ≤ P^7/S^3) (hH : 0 < H) (hHq : H ≤ q)
    (hl : P^20 ≤ E*H) :
    ((q:ℝ)/H+1)*(C^2*q/(P^7/S^3-C)^2) ≤ 8*E^3*P^28*S^6 := by
  have he' := hc.trans_le he
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have hqH : (1:ℝ) ≤ (q:ℝ)/H := (one_le_div hH').mpr (by exact_mod_cast hHq)
  have h : (q:ℝ)/H ≤ E*P^11 := by
    rw [div_le_iff₀ hH',hq]
    convert mul_le_mul_of_nonneg_right hl (show 0 ≤ P^11 by positivity) using 1 <;> ring
  refine (mul_le_mul (show (q:ℝ)/H+1 ≤ 2*E*P^11 by linarith)
    (fixed_exponent hP hS hc he hq hB) (by positivity) (by positivity)).trans_eq ?_
  ring

theorem threshold_exponent (hP : 0 < P) (hS : 0 < S) (he : 16 ≤ E)
    (hq : (q:ℝ)=P^31) (hl : P^20 ≤ E*H) :
    P^7/S^3 < (49/512:ℝ)*(E^2/S)^3*(H/(q:ℝ))*((H:ℝ)^2/q)^2 := by
  have he' : 0 < E := by linarith
  have hh := pow_le_pow_left₀ (by positivity) hl 5
  have h1 := mul_le_mul_of_nonneg_left hh he'.le
  have h2 := mul_le_mul_of_nonneg_right he (show 0 ≤ (P^20)^5 by positivity)
  rw [hq]
  field_simp
  linarith only [h1,h2,show 0 < P^100 by positivity]

variable {K r : ℕ} {D : ℝ} [NeZero q]

/-- Substituting `S^3 = P^θ` gives exceptional exponent `28+2θ`.
The factor `E` absorbs subpower losses and the lower-window slack. -/
theorem power_window (hd : Loss q D) (hχ : CharBound q D) (hb : BoxBound q D)
    (hr : 0 < r) (hrK : r ≤ K) (hK : K ≤ 2*H) (hH : 0 < H) (hHq : 2*H ≤ q)
    (hk : 2*H*K ≤ q) (hscale : ((2*H:ℕ):ℝ)^2*K ≤ D*q*r^2)
    (hP : 0 < P) (hS : 0 < S) (he : 16 ≤ E) (hC : 1032*D^11 ≤ E)
    (hS' : E^2 ≤ S) (hq : (q:ℝ)=P^31) (hl : P^20 ≤ E*H)
    (hB : 2*(1032*D^11) ≤ P^7/S^3) :
    ∃ bad : Finset ℕ, (bad.card:ℝ) ≤ 8*E^3*P^28*S^6 ∧
    ∀ a < q, a.Coprime q → a ∉ bad →
      ∀ z n L R : ℕ, n ≤ H → L ≤ H → r ≤ R → R ≤ K → ∀ y : ZMod q,
        |window (row (Ioc z (z+n)) R a) L y - (n:ℝ)/q*L| < E^2/S * (H:ℝ)^2/q := by
  have hd' := zero_lt_one.trans_le hd.one
  have hc : 0 < 1032*D^11 := by positivity
  have hHq' : H ≤ q := by omega
  refine ⟨allFlagged q H r K (P^7/S^3),
    (allFlagged_size hd hχ hb hr hrK hK hHq hk hscale (by linarith)).trans
      (cover_exponent hP hS hc hC hq hB hH hHq' hl),?_⟩
  intro a ha hcop hg
  have he' : 0 < E := by linarith
  exact both_translations hH hHq' ha hcop hg (by positivity) ((div_le_one hS).mpr hS')
    (threshold_exponent hP hS he hq hl)

end BeyondBox.CommonFrequency
