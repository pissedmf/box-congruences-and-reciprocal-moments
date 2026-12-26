module

public import BeyondBox.Statistics.Markov

/-!
# A fixed family of prime sets suffices for all typicality tests
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Sieve PrimeBins ArithmeticFunction
open scoped ContDiff

namespace Size

variable {q δ C : ℝ}

variable {X p r : ℕ} {S : Finset ℕ}

abbrev Family := Option (Option BoxIndex)

def family (X : ℕ) (q : ℝ) : Family → Finset ℕ
  | none => smallPrimes X
  | some none => medium q
  | some (some j) => primes q j

theorem family_card : Fintype.card Family = 10000 := by
  simp [Family,BoxIndex]

structure Ready (X : ℕ) (q : ℝ) : Prop where
  large : 40000000000 ≤ q
  floor : N q ≤ X
  mean : mass (smallPrimes X) ≤ 10000.1*q

namespace Ready

variable (h : Ready X q)
include h

theorem one : 1 ≤ q := by linarith [h.large]

theorem medium_le : (medium q).card ≤ X := by
  apply Nat.cast_le (α := ℝ) |>.mp
  have hs : Y q ≤ L q := exp_le_exp.mpr (by linarith [h.one])
  exact (medium_size q).trans ((exp_le_exp.mpr hs).trans h.floor)

omit h in
theorem setup (hm : Mertens) :
    ∀ᶠ q : ℝ in atTop, ∀ ⦃X : ℕ⦄, N q ≤ X → (X:ℝ) < exp (2*L q) → Ready X q := by
  obtain ⟨B,hB⟩ := hm
  filter_upwards [eventually_ge_atTop (40000000000:ℝ),
    eventually_ge_atTop (10*(B+2))] with q hq hb
  intro X hX heX
  refine ⟨hq,hX,?_⟩
  have hs : smallPrimes X ⊆ before (2*L q) := by
    intro p hp
    have hp' := small_prime hp
    apply mem_before.mpr
    exact ⟨hp',(log_lt_iff_lt_exp (by exact_mod_cast hp'.pos)).mpr
      (lt_of_le_of_lt (by exact_mod_cast (mem_Icc.mp (small_subset X hp)).2) heX)⟩
  have ha : mass (smallPrimes X) ≤ mass (before (2*L q)) :=
    sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
  have hl : 20 ≤ 2*L q := by unfold L; linarith [add_one_le_exp (10000*q)]
  have he := hB _ hl
  rw [log_mul (by norm_num) (show L q ≠ 0 from (exp_pos _).ne'),
    show log (L q) = 10000*q from log_exp _] at he
  have ht : 1/(2*L q)^2 ≤ 1 :=
    div_le_self zero_le_one (one_le_pow₀ (by linarith))
  exact ha.trans (by linarith [(abs_le.mp he).2,log_two_lt_d9])

theorem bin_mass (hm : Mertens) (j : BoxIndex) : |mass (primes q j) - q| ≤ 2 := by
  obtain ⟨B,he,hb⟩ := actual hm h.large
  rw [← he]
  exact hb.masses j

end Ready

end Size

end BeyondBox.Pairs
