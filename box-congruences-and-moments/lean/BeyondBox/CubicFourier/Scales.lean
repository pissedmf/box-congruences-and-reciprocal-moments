module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import BeyondBox.CubicFourier.Loss
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Power savings for the three specified prime scales
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

def delta (H lam : ℝ) := H ^ (-1 / 8 + lam)
def zeroDelta (H : ℝ) := H ^ (-1 / 32 : ℝ)
def band (H κ lam : ℝ) := H ^ (2 * κ - 3 + lam)
def low (H : ℝ) := H ^ (3 / 8 : ℝ)
def choice (κ : ℝ) := min (1 / 200) ((25 / 8 - 2 * κ) / 6)

theorem choice_valid {κ : ℝ} (hk : κ < 25 / 16) :
    0 < choice κ ∧ choice κ < 1 / 100 ∧ 5 * choice κ < 25 / 8 - 2 * κ := by
  unfold choice
  have h1 : min (1 / 200 : ℝ) ((25 / 8 - 2 * κ) / 6) ≤ 1 / 200 := min_le_left _ _
  have h2 : min (1 / 200 : ℝ) ((25 / 8 - 2 * κ) / 6) ≤ _ := min_le_right _ _
  exact ⟨lt_min (by norm_num) (by linarith), by linarith, by linarith⟩

variable {H κ lam : ℝ}

/-- We retain the same exponent for the modulus and the normalized error. -/
theorem band_saving (hH : 1 ≤ H) (hk : 3 / 2 < κ) (hl : 0 < lam)
    (hu : lam < 1 / 100) (he : 5 * lam < 25 / 8 - 2 * κ) :
    1 ≤ band H κ lam ∧ 0 < low H ∧
    band H κ lam * delta H lam ≤ H ^ (-lam) ∧
    band H κ lam ^ 2 / low H ≤ H ^ (-lam) ∧ zeroDelta H ≤ H ^ (-lam) := by
  have hp : 0 < H := by linarith
  unfold band delta low zeroDelta
  refine ⟨Real.one_le_rpow hH (by linarith), by positivity, ?_, ?_, ?_⟩
  · rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  · rw [sq, ← Real.rpow_add hp, ← Real.rpow_sub hp]
    exact Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_le hH (by linarith)

/-- Recover the factor 64 from the top ends of the prime intervals and the floor. -/
theorem shifts_size {m p a t : ℝ} (hH : 1 ≤ H) (hm : 0 < m) (hm' : m ≤ H ^ lam)
    (hp : 0 < p) (hp' : p ≤ 2 * H ^ a) (hr : lam + a + a ≤ 1 + t)
    (hfit : 1 ≤ H / m / p ^ 2) :
    1 ≤ 64 * (⌊H / m / p ^ 2⌋₊ : ℝ) ^ 2 * (H ^ t) ^ 2 := by
  have h : 0 < H := by linarith
  let T : ℝ := ⌊H / m / p ^ 2⌋₊
  have hT : 1 ≤ T := by
    have : 1 ≤ ⌊H / m / p ^ 2⌋₊ := Nat.le_floor (by simpa using hfit)
    dsimp [T]
    exact_mod_cast this
  have hT0 : 0 < T := by linarith
  have hpT : H / m / p ^ 2 ≤ 2 * T := by
    have hh : H / m / p ^ 2 < T + 1 := Nat.lt_floor_add_one _
    linarith
  have hr' : H ^ lam * H ^ a * H ^ a ≤ H * H ^ t := by
    rw [← Real.rpow_add h, ← Real.rpow_add h]
    simpa only [Real.rpow_add h 1, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hH hr
  have h₁ : 1 ≤ 8 * T * H ^ t := by
    apply le_of_mul_le_mul_left _ h
    calc
      _ = H := mul_one _
      _ ≤ 2 * T * p ^ 2 * m := (div_le_iff₀ hm).mp ((div_le_iff₀ (sq_pos_of_pos hp)).mp hpT)
      _ ≤ 2 * T * (2 * H ^ a) ^ 2 * H ^ lam := by gcongr
      _ = 8 * T * (H ^ lam * H ^ a * H ^ a) := by ring
      _ ≤ 8 * T * (H * H ^ t) := mul_le_mul_of_nonneg_left hr' (by positivity)
      _ = _ := by ring
  have h₂ := pow_le_pow_left₀ zero_le_one h₁ 2
  rw [one_pow] at h₂
  exact h₂.trans_eq (by dsimp [T]; ring)

theorem terminal_saving {m p : ℝ} (hH : 1 ≤ H) (hm : 0 < m) (hm' : m ≤ H ^ lam)
    (hk : 3 / 2 < κ) (hu : κ < 25 / 16) (hl : 0 < lam)
    (hp : H ^ (κ - 13 / 16) ≤ p) (hp' : p ≤ 2 * H ^ (κ - 13 / 16)) :
    p ^ 2 ≤ 4 * (H / m) ^ 2 * (delta H lam ^ 2) ^ 2 ∧
      1 / p ≤ (delta H lam ^ 2) ^ 2 := by
  have h : 0 < H := by linarith
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  unfold delta
  constructor
  · have ht : H ^ (κ - 13 / 16) * H ^ lam ≤ H * (H ^ (-1 / 8 + lam)) ^ 2 := by
      rw [sq, ← Real.rpow_add h, ← Real.rpow_add h]
      conv_rhs => lhs; rw [← Real.rpow_one H]
      rw [← Real.rpow_add h]
      exact Real.rpow_le_rpow_of_exponent_le hH (by linarith)
    have hb : p ≤ 2 * (H / m) * (H ^ (-1 / 8 + lam)) ^ 2 := by
      apply le_of_mul_le_mul_right _ hm
      calc
        _ ≤ 2 * H ^ (κ - 13 / 16) * H ^ lam := by gcongr
        _ ≤ 2 * (H * (H ^ (-1 / 8 + lam)) ^ 2) := by rw [mul_assoc]; gcongr
        _ = _ := by field_simp
    exact (pow_le_pow_left₀ hp0.le hb 2).trans_eq (by ring)
  · refine (one_div_le_one_div_of_le (by positivity) hp).trans ?_
    rw [one_div, ← Real.rpow_neg h.le, sq, sq, ← Real.rpow_add h, ← Real.rpow_add h]
    exact Real.rpow_le_rpow_of_exponent_le hH (by linarith)

end BeyondBox.CubicFourier

namespace BeyondBox.CubicFourier

open Filter Topology

/-- Order-two decay in a telescoping form. -/
def decay (B : ℝ) (n : ℕ) := 1 / ((B + n) * (B + n + 1))

theorem decay_sum {B : ℝ} (h : 0 < B) (N : ℕ) :
    ∑ n ∈ range N, decay B n ≤ 1 / B := by
  have he (n : ℕ) : decay B n = (1 / (B + n) - 1 / (B + (n + 1 : ℕ))) := by
    unfold decay
    push_cast
    rw [← add_assoc]
    field_simp
    ring
  have exact_sum (m : ℕ) : (∑ n ∈ range m, decay B n) = 1 / B - 1 / (B + m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, he m]
      ring
  rw [exact_sum]
  exact sub_le_self _ (by positivity)

theorem decay_nonneg {B : ℝ} (h : 0 < B) (n : ℕ) : 0 ≤ decay B n := by
  unfold decay
  positivity

/-- Once n+1 reaches the smallest prime scale P, the B-profile can be replaced
by the wider P-profile at constant cost. -/
theorem decay_tail {B P : ℝ} (hB : 1 ≤ B) (hP : 0 < P) (n : ℕ) (hn : P ≤ n + 1) :
    decay B n ≤ 4 * decay P n := by
  have hb : 0 < B := by linarith
  have h₁ : P + n ≤ 2 * (B + n) := by linarith
  have h₂ : P + n + 1 ≤ 2 * (B + n + 1) := by linarith
  unfold decay
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)

/-- No sharp cut-off is needed. Only the modes below P need the two-step bound. -/
theorem mode_envelope {B P M C δ : ℝ} (hB : 1 ≤ B) (hP : 0 < P) (hM : 0 ≤ M)
    (hC : 0 ≤ C) (hd : 0 ≤ δ) (n : ℕ) (w f : ℂ)
    (hw : ‖w‖ ≤ M * B ^ 2 * decay B n)
    (hf : ‖f‖ ≤ C) (hg : (n : ℝ) + 1 < P → ‖f‖ ≤ C * δ) :
    ‖w * f‖ ≤ M * C * B ^ 2 * (δ * decay B n + 4 * decay P n) := by
  have hb : 0 < B := by linarith
  have hdB := decay_nonneg hb n
  have hdP := decay_nonneg hP n
  rw [norm_mul]
  rcases lt_or_ge ((n : ℝ) + 1) P with h|h
  · apply (mul_le_mul hw (hg h) (norm_nonneg _) (by positivity)).trans
    rw [mul_add]
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)
  · apply (mul_le_mul hw hf (norm_nonneg _) (by positivity)).trans
    calc
      _ = M * C * B ^ 2 * decay B n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((decay_tail hB hP n h).trans (le_add_of_nonneg_left (mul_nonneg hd hdB))) (by positivity)

theorem nonzero_sum {B P M C δ : ℝ} (hB : 1 ≤ B) (hP : 0 < P) (hM : 0 ≤ M)
    (hC : 0 ≤ C) (hd : 0 ≤ δ) (w f : ℕ → ℂ)
    (hw : ∀ n, ‖w n‖ ≤ M * B ^ 2 * decay B n)
    (hf : ∀ n, ‖f n‖ ≤ C) (hg : ∀ n : ℕ, (n : ℝ) + 1 < P → ‖f n‖ ≤ C * δ) (N : ℕ) :
    ‖∑ n ∈ range N, w n * f n‖ ≤ M * C * (B * δ + 4 * (B ^ 2 / P)) := by
  have hb : 0 < B := by linarith
  refine (norm_sum_le_of_le _ fun n _ => mode_envelope hB hP hM hC hd n _ _ (hw n)
    (hf n) (hg n)).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (decay_sum hb N) hd)
      (mul_le_mul_of_nonneg_left (decay_sum hP N) (by norm_num : (0 : ℝ) ≤ 4)))
    (by positivity)).trans_eq ?_
  field_simp

/-- For a bandwidth smaller than one, rapid decay suffices at every nonzero mode. -/
theorem flat_sum {B M C : ℝ} (hB : 0 < B) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (w f : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ M * B ^ 2 * decay B n)
    (hf : ∀ n, ‖f n‖ ≤ C) (N : ℕ) :
    ‖∑ n ∈ range N, w n * f n‖ ≤ M * C * B := by
  have h (n : ℕ) : ‖w n * f n‖ ≤ M * C * B ^ 2 * decay B n := by
    rw [norm_mul]
    have h0 := decay_nonneg hB n
    exact (mul_le_mul (hw n) (hf n) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine (norm_sum_le_of_le _ fun n _ => h n).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (decay_sum hB N) (by positivity)).trans_eq ?_
  field_simp

/-- Symmetric Poisson truncations suffice for the frequency argument. -/
theorem poisson_limit {S A W : ℂ} {Z E : ℝ} (u v : ℕ → ℂ)
    (h : Tendsto (fun N => S + (u N + v N)) atTop (𝓝 A))
    (hz : ‖S - W‖ ≤ Z) (hu : ∀ N, ‖u N‖ ≤ E) (hv : ∀ N, ‖v N‖ ≤ E) :
    ‖A - W‖ ≤ Z + 2 * E := by
  refine le_of_tendsto ((h.sub_const W).norm) (Eventually.of_forall fun N => ?_)
  change ‖S + (u N + v N) - W‖ ≤ _
  rw [show S + (u N + v N) - W = S - W + (u N + v N) by ring, two_mul]
  exact (norm_add_le _ _).trans (add_le_add hz ((norm_add_le _ _).trans (add_le_add (hu N) (hv N))))

end BeyondBox.CubicFourier
