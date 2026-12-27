module

public import BeyondBox.FieldProducts.Scales
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.NormNum

/-!
# Combining squarefree ramification supports
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.FieldProducts

/-- The squarefree part with the same prime divisors, including even
valuations. In applications all arguments will be nonzero. -/
def supportRad (n : ℕ) := ∏ p ∈ n.primeFactors, p

theorem dvd_supportRad {n m : ℕ} (hn : Squarefree n) (hm : m ≠ 0)
    (h : n ∣ m) : n ∣ supportRad m := by
  have hdiv := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ ↦ p) (Nat.primeFactors_mono h hm)
  rwa [Nat.prod_primeFactors_of_squarefree hn] at hdiv

/-- The radical and the subset of primes from the fixed product recover
the variable squarefree integer. -/
theorem recover_squarefree {P n m : ℕ} (hP : P ≠ 0)
    (hn : Squarefree n) (hm : Squarefree m)
    (hs : supportRad (P * n) = supportRad (P * m))
    (ht : P.primeFactors ∩ n.primeFactors = P.primeFactors ∩ m.primeFactors) :
    n = m := by
  have hu := congrArg Nat.primeFactors hs
  simp only [supportRad, Nat.primeFactors_prod_primeFactors] at hu
  rw [Nat.primeFactors_mul hP hn.ne_zero, Nat.primeFactors_mul hP hm.ne_zero] at hu
  have h : n.primeFactors = m.primeFactors := by
    ext p
    by_cases hp : p ∈ P.primeFactors
    · have he : p ∈ P.primeFactors ∩ n.primeFactors ↔ p ∈ P.primeFactors ∩ m.primeFactors := by
        rw [ht]
      simpa [hp] using he
    · have he : p ∈ P.primeFactors ∪ n.primeFactors ↔ p ∈ P.primeFactors ∪ m.primeFactors := by
        rw [hu]
      simpa [hp] using he
  calc
    n = supportRad n := (Nat.prod_primeFactors_of_squarefree hn).symm
    _ = supportRad m := by unfold supportRad; rw [h]
    _ = m := Nat.prod_primeFactors_of_squarefree hm

/-- Good squarefree discriminant roots up to a real cutoff. -/
def rootsUpTo (good : ℕ → Prop) (Y : ℝ) : Finset ℕ :=
  (Icc 2 ⌊Y⌋₊).filter good

/-- Radicands covered by many distinct good roots. A positive squarefree
radicand > 1 gives one quadratic field of each sign. -/
def radicands (good : ℕ → Prop) (h X : ℝ) : Finset ℕ :=
  (Icc 2 ⌊X / 4⌋₊).filter fun N ↦ Squarefree N ∧
    ∃ u : Finset ℕ, h ≤ (u.card : ℝ) ∧ ∀ n ∈ u, 2 ≤ n ∧ good n ∧ n ∣ N

theorem roots_mem {good : ℕ → Prop} {Y : ℝ} {n : ℕ} (hn : n ∈ rootsUpTo good Y) :
    2 ≤ n ∧ good n ∧ (n : ℝ) ≤ Y := by
  obtain ⟨hi, hg⟩ := mem_filter.mp hn
  obtain ⟨h, h'⟩ := mem_Icc.mp hi
  exact ⟨h, hg, (Nat.le_floor_iff' (by omega)).mp h'⟩

/-- Count all possible radicands with multiplicity at most the number of
subsets of the prime divisors of the fixed product. It suffices to start
with `h` fixed roots. A variable root that repeats one is harmless. -/
theorem radical_count (good : ℕ → Prop) (sq : ∀ n, good n → Squarefree n)
    (u : Finset ℕ) (hu : ∀ a ∈ u, 2 ≤ a ∧ good a) {h X Y : ℝ}
    (hu' : h ≤ (u.card : ℝ))
    (hY : 4 * (↑(∏ a ∈ u, a) : ℝ) * Y ≤ X) :
    ((rootsUpTo good Y).card : ℝ) ≤
      (2 : ℝ) ^ (∏ a ∈ u, a).primeFactors.card * (radicands good h X).card := by
  let P := ∏ a ∈ u, a
  have hP : 0 < P := prod_pos fun a ha ↦ by have := (hu a ha).1; omega
  let f (n : ℕ) := (P.primeFactors ∩ n.primeFactors, supportRad (P * n))
  have hmem (n) (hn : n ∈ rootsUpTo good Y) : f n ∈ P.primeFactors.powerset ×ˢ radicands good h X := by
    obtain ⟨hn₂, hg, hny⟩ := roots_mem hn
    have hpn : 0 < P * n := Nat.mul_pos hP (by omega)
    have hrad : 0 < supportRad (P * n) :=
      Nat.pos_of_ne_zero (Nat.squarefree_prod_primeFactors _).ne_zero
    have hnrad := dvd_supportRad (sq n hg) hpn.ne' (dvd_mul_left n P)
    have hbound : (supportRad (P * n) : ℝ) ≤ X / 4 := by
      have hle : supportRad (P * n) ≤ P * n :=
        Nat.le_of_dvd hpn (Nat.prod_primeFactors_dvd _)
      have he : (supportRad (P * n) : ℝ) ≤ P * (n : ℝ) := by exact_mod_cast hle
      have hl := he.trans (mul_le_mul_of_nonneg_left hny (Nat.cast_nonneg P))
      change 4 * (P : ℝ) * Y ≤ X at hY
      linarith
    refine mem_product.mpr ⟨mem_powerset.mpr inter_subset_left, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hn₂.trans (Nat.le_of_dvd hrad hnrad), Nat.le_floor hbound⟩,
        Nat.squarefree_prod_primeFactors _, u, hu', ?_⟩⟩
    intro a ha
    refine ⟨(hu a ha).1, (hu a ha).2, dvd_supportRad (sq _ (hu a ha).2) hpn.ne' ?_⟩
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem (fun x : ℕ ↦ x) ha) _
  have hi : Set.InjOn f ↑(rootsUpTo good Y) := by
    intro n hn m hm he
    exact recover_squarefree hP.ne' (sq _ (roots_mem hn).2.1) (sq _ (roots_mem hm).2.1)
      (congrArg Prod.snd he) (congrArg Prod.fst he)
  have hcard := card_le_card_of_injOn f (t := P.primeFactors.powerset ×ˢ radicands good h X)
    hmem hi
  rw [card_product, card_powerset] at hcard
  exact_mod_cast hcard

/-- The subpower multiplicity estimate is uniform in the preselected roots.
For large enough fixed `y`, each prime ≥ `y` pays for a factor of 2. -/
theorem labels_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ D > (0 : ℝ), ∀ n : ℕ, 0 < n →
      (2 : ℝ) ^ n.primeFactors.card ≤ D * (n : ℝ) ^ δ := by
  obtain ⟨y, hy⟩ := ((tendsto_rpow_atTop hδ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop 2) |>.exists
  change (2 : ℝ) ≤ (y : ℝ) ^ δ at hy
  refine ⟨2 ^ y, by positivity, fun n hn ↦ ?_⟩
  let s := n.primeFactors.filter (y ≤ ·)
  have hsub : n.primeFactors ⊆ range y ∪ s := by
    intro p hp
    rcases lt_or_ge p y with h | h
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp, h⟩)
  have hc : n.primeFactors.card ≤ y + s.card := by
    simpa only [card_range] using (card_le_card hsub).trans (card_union_le _ _)
  have hys : y ^ s.card ≤ n := by
    have hd : (∏ p ∈ s, p) ∣ n :=
      (prod_dvd_prod_of_subset _ _ (fun p : ℕ ↦ p) (filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd _)
    rw [← prod_const]
    apply le_trans _ (Nat.le_of_dvd hn hd)
    exact prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun p hp ↦ (mem_filter.mp hp).2
  calc
    _ ≤ (2 : ℝ) ^ (y + s.card) := pow_le_pow_right₀ (by norm_num) hc
    _ = 2 ^ y * (2 : ℝ) ^ s.card := pow_add _ _ _
    _ ≤ (2 : ℝ) ^ y * ((y : ℝ) ^ δ) ^ s.card :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hy _) (by positivity)
    _ = (2 : ℝ) ^ y * ((y : ℝ) ^ s.card) ^ δ := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg y), mul_comm (s.card : ℝ),
        Real.rpow_mul (Nat.cast_nonneg y), Real.rpow_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hys) hδ.le) (by positivity)

end BeyondBox.FieldProducts
