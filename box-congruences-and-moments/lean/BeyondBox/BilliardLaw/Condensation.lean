module

public import BeyondBox.BilliardLaw.Criterion
public import Mathlib.Analysis.PSeries

/-!
# Ordinary series and logarithmic condensation
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

/-- The ordinary and dyadic versions of a logarithmically weighted test. -/
def fine (ψ : ℕ → ℝ) (u v : ℝ) (n : ℕ) : ℝ :=
  ψ n / ((n : ℝ) * ((log n) ^ u * (log (log n)) ^ v))

def coarse (ψ : ℕ → ℝ) (u v : ℝ) (i : ℕ) : ℝ :=
  ψ (2 ^ i) / ((i : ℝ) ^ u * (log i) ^ v)

theorem eventual_comparison {f g : ℕ → ℝ} (hg : Summable g)
    (h : ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ g n) : Summable f := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun n => (hN (n+N) (by omega)).1)
    (fun n => (hN (n+N) (by omega)).2) ((summable_nat_add_iff N).mpr hg)

theorem nat_log_tendsto : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem nat_loglog_tendsto : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
  tendsto_log_atTop.comp nat_log_tendsto

private theorem fine_mono {ψ : ℕ → ℝ} (hψ : Gauge ψ) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∀ᶠ k in atTop, 0 ≤ fine ψ u v k ∧ fine ψ u v (k + 1) ≤ fine ψ u v k := by
  filter_upwards [nat_log_tendsto.eventually_gt_atTop 1,eventually_ge_atTop 1] with k hk hk'
  have hl : 0 < log k := by linarith
  have hl' := log_pos hk
  have hp := hψ.pos k hk'
  have hk₀ : (0 : ℝ) < k := by positivity
  have hks : (k : ℝ) ≤ ((k+1 : ℕ) : ℝ) := by simp
  have hks' := log_le_log hk₀ hks
  have hks'' := log_le_log hl hks'
  have h₁ := hl.trans_le hks'
  have h₂ := hl'.trans_le hks''
  unfold fine
  refine ⟨by positivity, ?_⟩
  refine (div_le_div_of_nonneg_right (hψ.anti hk' (Nat.le_succ k)) (by positivity)).trans ?_
  refine div_le_div_of_nonneg_left hp.le (by positivity) ?_
  exact mul_le_mul hks (mul_le_mul (rpow_le_rpow hl.le hks' hu)
    (rpow_le_rpow hl'.le hks'' hv) (by positivity) (by positivity)) (by positivity) (by positivity)

theorem loglog_dyadic {i : ℕ} (hi : 1 < log i) :
    (1 / 2) * log i ≤ log (log (X i)) ∧ log (log (X i)) ≤ log i := by
  have hp : 0 < (i : ℝ) := by
    have hn : i ≠ 0 := by rintro rfl; norm_num at hi
    positivity
  have h₂ : log (log 2) ≤ 0 :=
    log_nonpos (by positivity) (by linarith [log_two_lt_d9])
  rw [X_log, log_mul hp.ne' (by positivity)]
  constructor <;> linarith [loglog_two_lower]

theorem dyadic_squeeze {ψ : ℕ → ℝ} (hψ : Gauge ψ) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) {i : ℕ} (hi : 1 < log i) :
    0 ≤ coarse ψ u v i ∧
      coarse ψ u v i ≤ X i * fine ψ u v (2 ^ i) ∧
      X i * fine ψ u v (2 ^ i) ≤
        (1 / ((log 2) ^ u * (1 / 2 : ℝ) ^ v)) * coarse ψ u v i := by
  have hi₀ : 0 < (i : ℝ) := by
    have hn : i ≠ 0 := by rintro rfl; norm_num at hi
    positivity
  have h₁ : 0 < log i := by linarith
  have h₂ : 0 < log (X i) := by rw [X_log]; positivity
  obtain ⟨hlo,hhi⟩ := loglog_dyadic hi
  have h₃ : 0 < log (log (X i)) := by linarith
  have h₄ : log (X i) ≤ (i : ℝ) := by
    rw [X_log]
    exact mul_le_of_le_one_right hi₀.le (by linarith [log_two_lt_d9])
  let D := (i : ℝ) ^ u * (log i) ^ v
  let A := (log (X i)) ^ u * (log (log (X i))) ^ v
  let C := (log 2) ^ u * (1 / 2 : ℝ) ^ v
  have hp := hψ.dyadic_pos i
  have hx := X_pos i
  have hd : 0 < D := by unfold D; positivity
  have ha : 0 < A := by unfold A; positivity
  have hc : 0 < C := by unfold C; positivity
  have he : X i * fine ψ u v (2 ^ i) = ψ (2 ^ i) / A := by
    rw [fine, show ((2 ^ i : ℕ) : ℝ) = X i by simp [X]]
    change X i * (ψ (2 ^ i) / (X i * A)) = _
    field_simp
  have hsmall : C * D ≤ A := by
    unfold C D A
    rw [mul_mul_mul_comm, ← mul_rpow (by positivity) hi₀.le,
      ← mul_rpow (by norm_num) h₁.le, mul_comm (log 2), ← X_log]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hlo hv) (by positivity)
  have hbig : A ≤ D :=
    mul_le_mul (rpow_le_rpow h₂.le h₄ hu) (rpow_le_rpow h₃.le hhi hv)
      (by positivity) (by positivity)
  rw [he]
  exact ⟨(div_pos hp hd).le, div_le_div_of_nonneg_left hp.le ha hbig,
    (div_le_div_of_nonneg_left hp.le (mul_pos hc hd) hsmall).trans
      (le_of_eq (show ψ (2 ^ i) / (C * D) = (1 / C) * (ψ (2 ^ i) / D) by field_simp))⟩

theorem logarithmic_condensation {ψ : ℕ → ℝ} (hψ : Gauge ψ) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Summable (fine ψ u v) ↔ Summable (coarse ψ u v) := by
  have h := fine_mono hψ hu hv
  rw [← summable_condensed_iff_of_eventually_nonneg (f := fine ψ u v) (h.mono fun _ ht => ht.1)
    (h.mono fun _ ht => ht.2)]
  have hi := nat_log_tendsto.eventually_gt_atTop 1
  constructor
  · exact fun hs => eventual_comparison hs (hi.mono fun _ h' =>
      ⟨(dyadic_squeeze hψ hu hv h').1,(dyadic_squeeze hψ hu hv h').2.1⟩)
  · intro hs
    refine eventual_comparison (hs.mul_left (1 / ((log 2) ^ u * (1 / 2 : ℝ) ^ v))) ?_
    filter_upwards [hi] with i hi'
    obtain ⟨h₁,h₂,h₃⟩ := dyadic_squeeze hψ hu hv hi'
    exact ⟨h₁.trans h₂,h₃⟩

end BeyondBox.BilliardLaw
