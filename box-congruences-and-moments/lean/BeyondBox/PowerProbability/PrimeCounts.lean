module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Extracting a long multiplicative interval of primes by Chebyshev bounds
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.PowerProbability

def primes (X : ℝ) := Nat.primesLE ⌊X⌋₊

def primeCount (X : ℝ) : ℝ := (primes X).card

def inSet (S : Set ℕ) (X : ℝ) := (primes X).filter fun p => p ∈ S

def positiveShare (S : Set ℕ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ X in atTop, η * primeCount X ≤ (inSet S X).card

theorem primeCount_eq (X : ℝ) : primeCount X = Nat.primeCounting ⌊X⌋₊ := by
  simp [primeCount, primes]

theorem primes_mem {p : ℕ} {X : ℝ} (hX : 0 ≤ X) :
    p ∈ primes X ↔ (p : ℝ) ≤ X ∧ Nat.Prime p := by
  rw [primes, Nat.mem_primesLE, Nat.le_floor_iff hX]

private theorem lower_count {X : ℝ} (hX : 4 ≤ X) :
    (X / 2) * log 2 / log X ≤ primeCount X := by
  have hn : 4 ≤ ⌊X⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hX)
  have hn' : (4 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast hn
  rw [primeCount_eq]
  refine le_trans ?_ (Chebyshev.pi_ge_of_four_le hn)
  refine div_le_div₀ (by positivity) ?_ (log_pos (by linarith)) ?_
  · exact mul_le_mul_of_nonneg_right (by linarith [Nat.lt_floor_add_one X]) (by positivity : 0 ≤ log 2)
  · exact log_le_log (by linarith) (Nat.floor_le (by linarith))

/-- The prime number theorem may be replaced by Chebyshev bounds. -/
theorem small_initial_segment {η : ℝ} (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ X in atTop,
      primeCount (θ * X) ≤ η / 4 * primeCount X := by
  let θ := η / 48
  have hθ : 0 < θ := by unfold θ; positivity
  refine ⟨θ, hθ, ?_⟩
  have hl : 0 < log 2 := log_pos (by norm_num)
  have ht : Tendsto (fun X : ℝ => θ * X) atTop atTop :=
    tendsto_id.const_mul_atTop hθ
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (-2 * log θ)),
    ht.eventually (Chebyshev.eventually_primeCounting_le hl)] with X hX hlog hpi
  change (Nat.primeCounting ⌊θ * X⌋₊ : ℝ) ≤ _ at hpi
  have hx : 0 < X := by linarith
  have hlx : 0 < log X := log_pos (by linarith)
  have hlt : log X / 2 ≤ log (θ * X) := by
    rw [log_mul hθ.ne' hx.ne']
    linarith
  have hfour : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    ring
  rw [primeCount_eq]
  refine hpi.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (lower_count hX)
    (show (0:ℝ) ≤ η / 4 by positivity)))
  rw [hfour]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hlt).trans_eq ?_
  unfold θ
  field_simp
  ring

theorem primeCount_large : Tendsto primeCount atTop atTop := by
  have h : Tendsto (fun X : ℝ => ⌊X⌋₊) atTop atTop := tendsto_nat_floor_atTop
  simpa only [Function.comp_def, ← primeCount_eq] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Nat.tendsto_primeCounting.comp h)

theorem share_two {S : Set ℕ} (hS : positiveShare S) :
    ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ p ∈ S ∧ r ∈ S ∧ r ≠ p := by
  obtain ⟨η, hη, hs⟩ := hS
  obtain ⟨X, hX, hx⟩ := (hs.and ((primeCount_large.const_mul_atTop hη).eventually
    (eventually_gt_atTop 1))).exists
  have hc : 1 < (inSet S X).card := by
    exact_mod_cast (hx.trans_le hX : (1 : ℝ) < (inSet S X).card)
  obtain ⟨p, hp, r, hr, hpr⟩ := one_lt_card.mp hc
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
  obtain ⟨h₃, h₄⟩ := mem_filter.mp hr
  exact ⟨p, r, (Nat.mem_primesLE.mp h₁).2, (Nat.mem_primesLE.mp h₃).2,
    h₂, h₄, hpr.symm⟩

theorem select_prime {S : Set ℕ} {X θ η : ℝ} (hX : 0 ≤ X) (hθ : 0 < θ)
    (hs : η * primeCount X ≤ (inSet S X).card)
    (ht : primeCount (θ * X) ≤ η / 4 * primeCount X)
    (B : Finset ℕ) (hB : (B.card : ℝ) < η / 2 * primeCount X) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∈ S ∧ θ * X < (p : ℝ) ∧ (p : ℝ) ≤ X ∧ p ∉ B := by
  by_contra h
  have hsub : inSet S X ⊆ primes (θ * X) ∪ B := by
    intro p hp
    obtain ⟨hp', hps⟩ := mem_filter.mp hp
    obtain ⟨hpX, hpp⟩ := (primes_mem hX).mp hp'
    by_cases he : θ * X < (p : ℝ)
    · exact mem_union_right _ (by by_contra hn; exact h ⟨p, hpp, hps, he, hpX, hn⟩)
    · exact mem_union_left _ ((primes_mem (by positivity)).mpr ⟨le_of_not_gt he, hpp⟩)
  have hh : ((inSet S X).card : ℝ) ≤ primeCount (θ * X) + (B.card : ℝ) := by
    unfold primeCount
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  linarith [Nat.cast_nonneg (α := ℝ) B.card]

end BeyondBox.PowerProbability
