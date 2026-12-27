module

public import BeyondBox.SparseSieve.Powers
public import BeyondBox.MultiplierMoment.Removal
public import BeyondBox.SignedTest.Base
public import BeyondBox.MultiplierMoment.Endpoint

/-!
# Uniform suppression of all proper conductors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real MultiplierMoment BeyondBox.Pairs.Targets

/-- Coarse ranges suffice to separate every proper conductor. -/
structure Sizes (L : ℝ) (M N q K : ℕ) : Prop where
  large : 0 < L
  left : mag L 19.97 ≤ M
  right : mag L 19.97 ≤ N
  leftUpper : (M:ℝ) ≤ mag L 21
  rightUpper : (N:ℝ) ≤ mag L 21
  modulus : 1 < q
  cap : (q:ℝ) ≤ mag L 39.91
  rough : SparseSieve.rough (mag L 7.48) q
  cut : mag L 17 ≤ K

variable {q f M N K : ℕ} {a : ℤ} {L : ℝ}

theorem Sizes.volume (h : Sizes L M N q K) : q ≤ M*N := by
  have hl := h.large.le
  have hv := mul_le_mul h.left h.right (mag_pos _ _).le (by positivity)
  rw [mag_mul] at hv
  exact_mod_cast (h.cap.trans ((mag_mono hl (by norm_num)).trans hv) :
    (q:ℝ) ≤ M*N)

theorem Sizes.proper (h : Sizes L M N q K) (hf : f ∈ q.divisors) (hne : f ≠ q) :
    (f:ℝ) ≤ mag L 33 := by
  have he := (SignedTest.proper_quotient h.rough hf hne).trans h.cap
  refine le_trans ((le_div_iff₀ (mag_pos L 7.48)).mpr he) ?_
  rw [mag_div]
  exact mag_mono h.large.le (by norm_num)

theorem Sizes.divisors (h : Sizes L M N q K) :
    (q.divisors.card:ℝ) ≤ 64 := by
  have he : (q:ℝ) < mag L 7.48 ^ 6 := by
    rw [mag_pow]
    exact h.cap.trans_lt (mag_lt h.large (by norm_num))
  exact_mod_cast (SignedTest.divisor_count (mag_pos _ _) (by have := h.modulus; omega)
    h.rough he : q.divisors.card ≤ 2^6)

private theorem end_scales (h : Sizes L M N q K) (hf : (f:ℝ) ≤ mag L 33) :
    mag L 0.02 ^ 2 * f * mag L 2 ≤ (M:ℝ) * N ∧
    mag L 0.02 ^ 2 * mag L 2 ≤ K ∧
    mag L 0.02 ^ 3 * f * mag L 2 ≤ (N:ℝ) * K := by
  have hl := h.large.le
  have hp := mag_pos L 2
  refine ⟨?_,?_,?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hf (sq_nonneg _)) hp.le)
      (le_trans ?_ (mul_le_mul h.left h.right (mag_pos _ _).le (by positivity)))
    rw [mag_sq,mag_mul,mag_mul,mag_mul]
    exact mag_mono hl (by norm_num)
  · rw [mag_sq,mag_mul]
    exact (mag_mono hl (by norm_num)).trans h.cut
  · have ht := mag_pos L 0.02
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hf (by positivity)) hp.le)
      (le_trans ?_ (mul_le_mul h.right h.cut (mag_pos _ _).le (by positivity)))
    rw [mag_pow,mag_mul,mag_mul,mag_mul]
    exact mag_mono hl (by norm_num)

/-- The end estimate is invoked in finite form at each proper divisor. -/
theorem end_saving (h : Sizes L M N q K)
    (hT : Cost ⌊mag L 60⌋₊ (mag L 0.02))
    (ha : IsCoprime a (q:ℤ)) (hf : f ∈ q.divisors) (hne : f ≠ q) :
    |E f a M N K| ≤ 6/mag L 2 := by
  have hM : 0 < M := Nat.cast_pos.mp ((mag_pos _ _).trans_le h.left)
  have hN : 0 < N := Nat.cast_pos.mp ((mag_pos _ _).trans_le h.right)
  have hK : 0 < K := Nat.cast_pos.mp ((mag_pos _ _).trans_le h.cut)
  have hfp := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hf) (zero_lt_one.trans h.modulus)
  have ha' := ha.of_isCoprime_of_dvd_right
    (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_divisors hf))
  have hu := h.proper hf hne
  have hb : f*M ≤ ⌊mag L 60⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    refine le_trans (mul_le_mul hu h.leftUpper (by positivity) (mag_pos _ _).le) ?_
    rw [mag_mul]
    exact mag_mono h.large.le (by norm_num)
  let : NeZero f := ⟨hfp.ne'⟩
  let T := mag L 0.02
  have ht := hT.pos
  have hm := hT.harm M ((Nat.le_mul_of_pos_left _ hfp).trans hb)
  have hv := hT.harm f ((Nat.le_mul_of_pos_right _ hM).trans hb)
  have hp (n : ℕ) : 0 ≤ height n :=
    mul_nonneg (by norm_num) (log_nonneg (by simp))
  have hfm := hp M
  have hff := hp f
  have hg : |(f:ℝ) * F f a (initial M) (initial N) (initial K) - K*(M:ℝ)*N| ≤
      2 * T * (K*((f:ℝ)*T) + M*T*(N+(f:ℝ)*T)) := by
    refine (harmonic_end (hT.mono hb) ha' N K).trans ?_
    unfold T
    gcongr
  have he : E f a M N K =
      ((f:ℝ) * F f a (initial M) (initial N) (initial K) - K*(M:ℝ)*N) /
        ((M:ℝ)*N*K) := by
    rw [E,D]
    field_simp
  have hc := mag_pos L 2
  rw [he,abs_div,abs_of_pos (by positivity : 0 < (M:ℝ)*N*K),
    div_le_div_iff₀ (by positivity) hc]
  refine le_trans (mul_le_mul_of_nonneg_right hg hc.le) ?_
  obtain ⟨h₁,h₂,h₃⟩ := end_scales h hu
  unfold T
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) K),
    mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (M:ℝ)*N),
    mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α:=ℝ) M)]

end BeyondBox.SparseSieve
