module

public import BeyondBox.Cut.Step

/-!
# Paying for repeated cuts

For P the maximum flat count, let x be its d-th root with d a fixed
multiple of the total input and output dimensions. About x² shifts reduce
P by at least x. A fixed power of 1 + log P pays for all rounding and
doubling costs. The stopping threshold is independent of any epsilon.
-/

@[expose] public section

noncomputable section

namespace BeyondBox.Cut

def depth (n m : ℕ) := 4*(n+m+1)

def threshold (n m : ℕ) := (max (2 * overhead n) (Real.exp 1)) ^ depth n m

def ratio (d : ℕ) : ℝ := (d : ℝ) / (d + 1 : ℝ)

theorem depth_pos (n m : ℕ) : 0 < depth n m := by unfold depth; omega

theorem threshold_one (n m : ℕ) : 1 ≤ threshold n m := by
  apply one_le_pow₀
  exact (Real.one_le_exp_iff.mpr (by norm_num)).trans (le_max_right _ _)

theorem ratio_nonneg (d : ℕ) : 0 ≤ ratio d := by unfold ratio; positivity

theorem power_exists (n m : ℕ) :
    ∃ r : ℕ, 2 * overhead n * ratio (depth n m) ^ r ≤ 1 := by
  have hd := zero_lt_one.trans_le (one_le_overhead n)
  have hr : ratio (depth n m) < 1 := by
    unfold ratio
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨r,he⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < 1 / (2 * overhead n)) hr
  exact ⟨r, by rw [mul_comm]; exact ((lt_div_iff₀ (by positivity)).mp he).le⟩

theorem log_drop {d : ℕ} {P Q x : ℝ} (hx : Real.exp 1 ≤ x)
    (hp : x ^ d = P) (hq : 1 ≤ Q) (h : x * Q ≤ P) :
    1 + Real.log Q ≤ ratio d * (1 + Real.log P) := by
  have hxp := (Real.exp_pos _).trans_le hx
  have hqp := zero_lt_one.trans_le hq
  have hl : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hx
  have he : Real.log P = d * Real.log x := by rw [← hp, Real.log_pow]
  have hs := Real.log_le_log (mul_pos hxp hqp) h
  rw [Real.log_mul hxp.ne' hqp.ne'] at hs
  rw [ratio, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) d)]

theorem choose_step {n m : ℕ} {P : ℝ} (hP : threshold n m < P) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ)^n * (overhead n * k)^m < P ∧
      ∀ Q : ℝ, 1 ≤ Q → (k : ℝ) * Q ≤ overhead n * P →
        1 + Real.log Q ≤ ratio (depth n m) * (1 + Real.log P) := by
  let d := depth n m
  let x := P ^ ((d : ℝ)⁻¹)
  have hd : 0 < d := depth_pos n m
  have hp := zero_lt_one.trans_le ((threshold_one n m).trans hP.le)
  have he : x^d = P := Real.rpow_inv_natCast_pow hp.le hd.ne'
  have hx : max (2 * overhead n) (Real.exp 1) < x := by
    by_contra! h
    exact hP.not_ge (he ▸ pow_le_pow_left₀ (by unfold x; positivity) h d)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hx
  have hD := one_le_overhead n
  have hx1 : 1 < x := by linarith
  have xp := zero_lt_one.trans hx1
  let k := ⌈x^2⌉₊
  have hl : x^2 ≤ (k : ℝ) := Nat.le_ceil _
  have hu : (k : ℝ) ≤ 2 * x^2 := by
    have h' : (k : ℝ) < x^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith [one_le_pow₀ (n := 2) hx1.le]
  have hk : 1 ≤ (k : ℝ) := (one_le_pow₀ hx1.le).trans hl
  have hu' : overhead n * k ≤ x^3 := by
    calc
      _ ≤ overhead n * (2 * x^2) := mul_le_mul_of_nonneg_left hu (by linarith)
      _ = (2 * overhead n) * x^2 := by ring
      _ ≤ x * x^2 := mul_le_mul_of_nonneg_right h₁.le (by positivity)
      _ = _ := by ring
  refine ⟨k, Nat.one_le_cast.mp hk, ?_, fun Q hq hq' => log_drop h₂.le he hq ?_⟩
  · have hk' := (le_mul_of_one_le_left (Nat.cast_nonneg k) hD).trans hu'
    have hd' := zero_le_one.trans hD
    calc
      _ ≤ (x^3)^n * (x^3)^m :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hk' _)
          (pow_le_pow_left₀ (by positivity) hu' _) (by positivity) (by positivity)
      _ = x^(3*(n+m)) := by rw [← pow_add, pow_mul]
      _ < x^d := pow_lt_pow_right₀ hx1 (by unfold d depth; omega)
      _ = _ := he
  · apply le_of_mul_le_mul_left _ xp
    calc
      x * (x * Q) = x^2 * Q := by ring
      _ ≤ k * Q := mul_le_mul_of_nonneg_right hl (by linarith)
      _ ≤ overhead n * P := hq'
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hp.le

end BeyondBox.Cut
