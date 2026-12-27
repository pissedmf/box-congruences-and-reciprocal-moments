module

public import BeyondBox.MarkedComparison.Main

/-!
# Logarithmic sufficient conditions for the size bounds
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedThreshold

open BeyondBox.MarkedComparison Real

theorem half_log_two : 1/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at h
  linarith

theorem log_double {X n : ℕ} (hX : 2 ≤ X) (hn : n ≤ X) :
    log ((X+n:ℕ):ℝ) ≤ 2 * log X := by
  have he : X+n ≤ X^2 := by nlinarith
  have hx : 0 < X := by omega
  have hp : (0:ℝ) < ((X+n:ℕ):ℝ) := by positivity
  have h := log_le_log hp (by exact_mod_cast he : ((X+n:ℕ):ℝ) ≤ (X:ℝ)^2)
  simpa only [log_pow,Nat.cast_ofNat] using h

theorem tail_budget {X w n : ℕ} {P : ℝ} (hX : 2 ≤ X)
    (hn : 0 < n) (hnX : n ≤ X) (hw : P^2 ≤ w) (hp : 64 * (1 + log X) ≤ P) :
    displacement w (X*n) ≤ 1/P := by
  have hx : 0 < X := by omega
  have hl := log_natCast_nonneg X
  have hP : 0 < P := by linarith
  have hw' : 0 < (w:ℝ) := lt_of_lt_of_le (by positivity) hw
  have he : log ((X*n:ℕ):ℝ) ≤ 2 * log X := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    linarith [log_le_log (by exact_mod_cast hn : (0:ℝ) < n) (by exact_mod_cast hnX : (n:ℝ) ≤ X)]
  have hg : log ((X*n:ℕ):ℝ) / log 2 + 2 ≤ P := by
    have hd : log ((X*n:ℕ):ℝ) / log 2 ≤ (2 * log X)/(1/2) :=
      div_le_div₀ (by positivity) he (by norm_num) half_log_two
    linarith
  rw [displacement,← div_eq_mul_inv,div_le_div_iff₀ hw' hP,one_mul]
  exact (mul_le_mul_of_nonneg_right hg hP.le).trans ((sq P).symm.le.trans hw)


variable {κ : Type*} [Fintype κ]

theorem sizes_of_logs {D : Layout κ} {s : ℤ} {X K w : ℕ} {Z P R : ℝ}
    (hX : 2 ≤ X) (hwX : w ≤ X) (hs : 0 < s.natAbs) (hsw : s.natAbs ≤ w)
    (hp : P^2 ≤ w) (hZ : 64 * (1+log X) ≤ Z)
    (hlog : (1+log X)^((Fintype.card (Option κ) + 1)^2) ≤ Z)
    (hT : ((8 * Fintype.card κ * D.cap ^ K : ℕ) : ℝ) ≤ Z)
    (hR : 1 ≤ R) (hPR : Z^6 * R ≤ P) : Layout.Sizes D s X K w P Z R := by
  have hl := log_natCast_nonneg X
  have hZ' : 1 ≤ Z := by linarith
  have hP : Z ≤ P := (le_self_pow₀ hZ' (by norm_num : 6 ≠ 0)).trans
    ((le_mul_of_one_le_right (by positivity) hR).trans hPR)
  have hp' : 2 ≤ P := by linarith
  have hw : 1 < w := by
    have : (1:ℝ) < w := by nlinarith
    exact_mod_cast this
  have hsX := hsw.trans hwX
  have hm := log_le_log (by exact_mod_cast hw.le : (0:ℝ) < w) (by exact_mod_cast hwX : (w:ℝ) ≤ X)
  exact ⟨hw,hwX,hs,hsw,hp',hp,hlog,by linarith [log_double hX hsX],
    tail_budget hX hs hsX hp (hZ.trans hP),hT,by linarith,hPR⟩


end BeyondBox.MarkedThreshold
