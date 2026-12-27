module

public import BeyondBox.DivisorPoisson.Model
public import BeyondBox.DivisorPoisson.Uniform

/-!
# Two published prime estimates with explicit domains
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open MeasureTheory DivisorProfile Real

/-- Real parameters are logarithms of the two endpoints. -/
def primeRange (a b : ℝ) : Finset ℕ :=
  (range (⌊exp b⌋₊ + 1)).filter (fun p => p.Prime ∧ a < log p)

theorem mem_primeRange {a b : ℝ} {p : ℕ} :
    p ∈ primeRange a b ↔ p.Prime ∧ a < log p ∧ log p ≤ b := by
  rw [primeRange, mem_filter, mem_range, Nat.lt_succ_iff,
    Nat.le_floor_iff (exp_pos _).le]
  constructor
  · rintro ⟨hp, hp', h⟩
    exact ⟨hp',h,(log_le_iff_le_exp (by exact_mod_cast hp'.pos)).mpr hp⟩
  · rintro ⟨hp, hl, hu⟩
    exact ⟨(log_le_iff_le_exp (by exact_mod_cast hp.pos)).mp hu, hp, hl⟩

/-- Harper, *Almost sure large fluctuations of random multiplicative functions*,
Number Theory Result 2, specialized at zero real shift. In the twisted
estimate the frequency absorbs the fixed factor of two pi. -/
structure Harper (C c : ℝ) : Prop where
  bound : 0 ≤ C
  rate : 0 < c
  ordinary : ∀ a b : ℝ, log 100 ≤ a → a ≤ b →
    |harmonic (primeRange a b) - (log b - log a)| ≤ C
  twisted : ∀ a b t : ℝ, log 100 ≤ a → a ≤ b → t ≠ 0 →
    ‖∑ q ∈ primeRange a b, (q:ℂ)⁻¹ * phase (-t * log q)‖ ≤
      C / (|t| * a) + C * (1 + |t|) * exp (-c * sqrt a)

def squareCost (s : Finset ℕ) : ℝ := ∑ p ∈ s, ((p:ℝ)^2)⁻¹

/-- Ford, *Joint Poisson distribution of prime factors in sets*, Theorem 1
for singleton prime sets. Use one side of the total variation estimate,
drop denominators at least one and use u to the minus u at most 1/u.
The logarithm of the upper sieve threshold is U. -/
structure Ford (D : ℝ) : Prop where
  bound : 0 ≤ D
  estimate : ∀ (X U : ℝ), log 2 ≤ U → U ≤ log X → 1 < X →
    ∀ {J : ℕ} (P : Blocks J),
      (∀ j q, q ∈ P j → q.Prime ∧ log q ≤ U) →
      Set.PairwiseDisjoint (↑(univ : Finset (Fin J))) P →
      ∀ E : Set (Space P),
        (((Icc 1 ⌊X⌋₊).filter fun n => hit P n ∈ E).card:ℝ) * (↑⌊X⌋₊:ℝ)⁻¹ ≤
          (independent P).real E + D * (squareCost (allPrimes P) + U / log X)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem uniform_count {N : ℕ} {Y : Ω → ℕ} (hY : ∀ᵐ ω ∂μ, Y ω ∈ Icc 1 N)
    (h : ∀ n ∈ Icc 1 N, μ.real {ω | Y ω = n} = (N:ℝ)⁻¹)
    (E : ℕ → Prop) :
    μ.real {ω | E (Y ω)} ≤ (((Icc 1 N).filter E).card : ℝ) * (N:ℝ)⁻¹ := by
  let A (n : ℕ) : Set Ω := {ω | Y ω = n}
  let s := (Icc 1 N).filter E
  have ha : {ω | E (Y ω)} ≤ᵐ[μ] ⋃ n ∈ s, A n := by
    filter_upwards [hY] with ω hω hω'
    exact Set.mem_iUnion₂.mpr ⟨Y ω, mem_filter.mpr ⟨hω,hω'⟩,rfl⟩
  refine (measureReal_mono_ae ha).trans ((measureReal_biUnion_finset_le _ A).trans ?_)
  rw [sum_congr rfl (show ∀ n ∈ s, μ.real (A n) = (N:ℝ)⁻¹ from
    fun n hn => h n (mem_filter.mp hn).1), sum_const, nsmul_eq_mul]

theorem repeated_prime_cost {N : ℕ} {Y : Ω → ℕ} (hm : Measurable Y)
    (hY : ∀ᵐ ω ∂μ, Y ω ∈ Icc 1 N)
    (h : ∀ n ∈ Icc 1 N, μ.real {ω | Y ω = n} = (N:ℝ)⁻¹)
    (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) :
    μ.real (⋃ p ∈ s, {ω | p^2 ∣ Y ω}) ≤ squareCost s := by
  refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum ?_)
  intro p hps
  have h0 := pow_pos (hp p hps).pos 2
  simpa only [Nat.cast_pow] using measureReal_dvd hm hY h h0

end BeyondBox.DivisorPoisson
