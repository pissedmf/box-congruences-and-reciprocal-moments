module

public import BeyondBox.ModularMoment.Rates

/-!
# A common square side and the adjacent moment scales
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.ModularMoment.Pair

open Hyperbola
open scoped Topology

open Real

structure Side (R N : ℝ) (H : ℕ) : Prop where
  pos : 0 < H
  long : 20 ≤ (1/R^20)*H
  upper : (H:ℝ) ≤ (1/R^20)*N
  lo : log N - 21*log R ≤ log H
  hi : log H ≤ log N - 20*log R

variable {τ R N : ℝ} {q d H K : ℕ}

namespace Stage
variable (s : Stage τ R N)
include s

theorem exists_side : ∃ H, Side R N H := by
  have hr := s.R_pos
  have hn := s.N_pos
  have hbig : R^42 ≤ N := by
    rw [← log_le_log_iff (by positivity) hn,log_pow]
    push_cast
    linarith [s.gain,s.logR]
  have hl : 20 * R^20 ≤ N/R^21 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hbig
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right s.lower (by positivity : 0 ≤ R^20))
      (by positivity : 0 ≤ R^21)).trans_eq (by ring)
  have h₂ : 1 ≤ N/R^21 := le_trans
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 20) (one_le_pow₀ s.R_one)) hl
  let H := ⌊N/R^20⌋₊
  have hu : (H:ℝ) ≤ N/R^20 := Nat.floor_le (by positivity)
  have ht : N/R^21 ≤ H := by
    have h₁ : 2 * (N/R^21) ≤ N/R^20 := by
      field_simp
      linarith [s.lower]
    have h' : N/R^20 < (H:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hp : (0:ℝ) < H := zero_lt_one.trans_le (h₂.trans ht)
  have hu' : (H:ℝ) ≤ (1/R^20)*N := hu.trans_eq (by ring)
  refine ⟨H, Nat.cast_pos.mp hp,?_,hu',?_,?_⟩
  · rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
    exact hl.trans ht
  · have hh := log_le_log (by positivity) ht
    rw [log_div hn.ne' (by positivity), log_pow] at hh
    simpa using hh
  · have hh := log_le_log hp hu
    rw [log_div hn.ne' (by positivity), log_pow] at hh
    simpa using hh

theorem reduced_log (w : Window R N q) (hd : d ∣ q) (hs : (d:ℝ) ≤ R^8) :
    log N ≤ log ((q/d:ℕ):ℝ) := by
  linarith [(Stage.modulus w hd hs).1,s.gain,s.logR]

theorem reduced_scale (w : Window R N q) (hd : d ∣ q) (hs : (d:ℝ) ≤ R^8) :
    N ≤ ((q/d:ℕ):ℝ) :=
  (log_le_log_iff s.N_pos (Nat.cast_pos.mpr (quotient_pos w.pos hd))).mp
    (s.reduced_log w hd hs)

theorem side_band {δ : ℝ} (ht : 50*τ ≤ δ)
    (w : Window R N q) (hd : d ∣ q) (hs : (d:ℝ) ≤ R^8)
    (b : Side R N H) (hl : (H:ℝ) / 2 ≤ K) (hu : (K:ℝ) ≤ 2 * H) :
    Band δ (q/d) K := by
  have hp := quotient_pos w.pos hd
  have hh := b.pos
  have hk : (0:ℝ) < K := lt_of_lt_of_le (by positivity) hl
  have hi := Stage.modulus w hd hs
  have hq := s.reduced_log w hd hs
  have ht' : 50 * log R ≤ δ * log ((q/d:ℕ):ℝ) := by
    rw [s.relation,← mul_assoc]
    exact mul_le_mul ht hq (log_nonneg s.site) (by linarith [s.pos])
  have he : log 2 ≤ log R := log_le_log (by norm_num) (by linarith [s.lower])
  have h₁ := log_le_log (by positivity) hl
  have h₂ := log_le_log hk hu
  rw [log_div (by positivity) (by norm_num)] at h₁
  rw [log_mul (by norm_num) (by positivity)] at h₂
  unfold Band
  constructor
  · rw [← log_le_log_iff (by positivity) hk, log_rpow (by positivity)]
    linarith [b.lo,s.logR]
  · rw [← log_le_log_iff hk (by positivity), log_rpow (by positivity)]
    linarith [b.hi,s.logR]

end Stage

end BeyondBox.ModularMoment.Pair
