module

public import BeyondBox.Pairs.PrimeBins

/-!
# A divisor smoothing theorem for the concrete prime intervals of B03
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter PrimeSum Buckets
open scoped ContDiff

namespace PrimeBins

open Divisor BeyondBox.Pairs.Fourier

def fits (q : ℝ) (m : ℕ) : Prop :=
  (∀ p ∈ m.primeFactors, ∃ j, p ∈ primes q j) ∧ Squarefree m ∧
    ∀ j, 1.999*q ≤ ((primes q j ∩ m.primeFactors).card:ℝ)

theorem actual (h : Mertens) {q : ℝ} (hq : 40000000000 ≤ q) :
    ∃ B : Buckets BoxIndex, B.primes = primes q ∧ B.Quality q 2 := by
  have hp : 0 ≤ q := by linarith
  have he : 20 ≤ exp q := by linarith [add_one_le_exp q]
  have ha (j : BoxIndex) : Accurate (primes q j) (lower q j) (upper q j) 2 := by
    apply accuracy h
    · exact he.trans (exp_le_exp.mpr
        (le_mul_of_one_le_right hp (by unfold level; simp)))
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hp)
  have hm (j) : 0 < mass (primes q j) := by
    have hb := (ha j).start
    rw [upper,lower,log_exp,log_exp,show q*(level j+1)-q*level j = q by ring] at hb
    linarith [(abs_le.mp hb).1]
  let B : Buckets BoxIndex := ⟨primes q,fun _ _ hp => (mem_segment.mp hp).1,separate q hp,hm⟩
  exact ⟨B,rfl,ha,by linarith,by unfold allowance; linarith,by linarith⟩

/-- The weighted smoothing lemma with the reciprocal-prime input displayed.
Here q = (log log N) / 10000, so exp (9920 q) = (log N)^0.992. -/
theorem divisor_smoothing (h : Mertens) {F : ℝ → ℂ} (b : ℝ)
    (hc : HasCompactSupport F) (hd : ContDiff ℝ ∞ F) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ q : ℝ in atTop, ∀ s : Finset ℕ, (∀ m ∈ s, fits q m) →
      ∑ m ∈ s, score (translate F b) m / m ≤ K * exp (9920*q) := by
  obtain ⟨K,hp,hk⟩ := smooth b hc hd
  refine ⟨K,hp,?_⟩
  filter_upwards [eventually_ge_atTop (40000000000:ℝ)] with q hq
  obtain ⟨B,he,hB⟩ := actual h hq
  intro s hs
  apply hk hB
  intro m hm
  unfold eligible supported counts group
  rw [he]
  exact hs m hm

end PrimeBins

end BeyondBox.Pairs
