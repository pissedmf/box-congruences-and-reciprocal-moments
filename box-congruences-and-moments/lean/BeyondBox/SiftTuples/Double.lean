module

public import BeyondBox.SiftTuples.Plan
public import BeyondBox.SiftTuples.Exceptional
public import BeyondBox.SiftTuples.Mertens

/-!
# Aggregating the pattern costs over every coordinate
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

/-- A single distinguished variable after selecting the largest scale. -/
structure SieveBox (ι J ρ : Type*) [Fintype ρ] where
  large : BandPlan J ρ
  rest : ι → BandPlan J ρ

namespace SieveBox

variable {ι J ρ : Type*} [Fintype ρ] [Fintype ι] (D : SieveBox ι J ρ)

def search (K : ℕ) : Finset (Finset J × (ι → Finset J)) :=
  D.large.choices K ×ˢ Fintype.piFinset fun i => (D.rest i).choices K

def component (t : Finset J × (ι → Finset J)) : PatternBox ι where
  large := D.large.interval t.1
  rest i := (D.rest i).interval (t.2 i)

theorem coverage {K : ℕ} {v : ℕ} {u : ι → ℕ}
    (hl : D.large.failsAll K v) (ho : ∀ i, (D.rest i).failsAll K (u i)) :
    ∃ t ∈ D.search K, (D.component t).allowedPair u v := by
  obtain ⟨s,hs,hs'⟩ := D.large.cover hl
  choose t ht hx using (fun i => (D.rest i).cover (ho i))
  exact ⟨(s,t), mem_product.mpr ⟨hs,Fintype.mem_piFinset.mpr ht⟩,
    Fintype.mem_piFinset.mpr hx, hs'⟩

theorem factor_sum (K : ℕ) (f : Finset J → ℝ) :
    (∑ t ∈ D.search K, (D.component t).bound * f t.1) =
      (∏ i, (D.rest i).totalUpper K 1) * ∑ A ∈ D.large.choices K, f A := by
  unfold search BandPlan.totalUpper
  rw [sum_product, prod_univ_sum, mul_sum]
  exact sum_congr rfl fun A _ => by rw [sum_mul]; rfl

def saving (c : ℕ) := (D.large.interval ∅).primeSaving c

theorem pattern_cost (K c : ℕ) (L W : ℝ) :
    patternCost (D.search K) D.component L W c =
      (∏ i, (D.rest i).totalUpper K 1) *
        (L * D.large.totalUpper K (D.saving c) + W * D.large.totalUpper K 1) := by
  have hp := D.factor_sum K (fun A => (D.large.interval A).upper (D.saving c))
  have ha := D.factor_sum K (fun A => (D.large.interval A).upper 1)
  change (∑ t ∈ D.search K, (D.component t).primeBound c) = _ at hp
  change (∑ t ∈ D.search K, (D.component t).allBound) = _ at ha
  rw [patternCost, hp, ha]
  unfold BandPlan.totalUpper
  ring

def budget (K c : ℕ) (L W ε : ℝ) :=
  (∏ i, (D.rest i).budget K ε 1) *
    (L * D.large.budget K ε (D.saving c) + W * D.large.budget K ε 1)

theorem pattern_cost_bound (K c : ℕ) {L W ε : ℝ} (hL : 0 ≤ L) (hW : 0 ≤ W)
    (ha : D.large.Accuracy K ε) (hb : ∀ i, (D.rest i).Accuracy K ε) :
    patternCost (D.search K) D.component L W c ≤ D.budget K c L W ε := by
  have hs : 0 ≤ D.saving c := ((D.large.interval ∅).primeSaving_pos c).le
  have ho := prod_le_prod₀ (s := univ)
    (fun i _ => (D.rest i).totalUpper_nonneg K zero_le_one)
    (fun i _ => (D.rest i).totalUpper_bound K zero_le_one (hb i))
  rw [D.pattern_cost]
  exact mul_le_mul ho (add_le_add
    (mul_le_mul_of_nonneg_left (D.large.totalUpper_bound K hs ha) hL)
    (mul_le_mul_of_nonneg_left (D.large.totalUpper_bound K zero_le_one ha) hW))
    (add_nonneg (mul_nonneg hL (D.large.totalUpper_nonneg K hs))
      (mul_nonneg hW (D.large.totalUpper_nonneg K zero_le_one)))
    ((prod_nonneg (fun i _ => (D.rest i).totalUpper_nonneg K zero_le_one)).trans ho)

end SieveBox

end BeyondBox.SiftTuples

/-!
# The exceptional tuple estimate including the prime sieve
-/

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

namespace SieveBox

variable {α ι J ρ : Type*} [Fintype ρ] [Fintype ι] (D : SieveBox ι J ρ)

/-- Every double failure belongs to a family with few occupied bands per list.
The input for prime powers is the unrestricted error on nonprime values. -/
theorem double_failure
    (A : Finset α) (u : α → ι → ℕ) (v : α → ℕ) (d : (ι → ℕ) → ℕ) (s : ℤ)
    (inj : Function.Injective fun x => (u x, v x))
    {K c r : ℕ} {ε : ℝ}
    (hl : ∀ x ∈ A, D.large.failsAll K (v x))
    (ho : ∀ x ∈ A, ∀ i, (D.rest i).failsAll K (u x i))
    (hc : 0 < c) (hs : 2 * r ≤ c)
    (hd : ∀ y : ι → ℕ, (∀ i, y i ∈ Ico (D.rest i).a (D.rest i).b) →
      0 < d y * s.natAbs ∧ d y * s.natAbs < 2 ^ r)
    (hz : ∀ x ∈ A, ∀ p ∈ D.large.extra, p < ((d (u x) : ℤ) * v x + s).natAbs)
    (ha : D.large.Accuracy K ε) (hb : ∀ i, (D.rest i).Accuracy K ε)
    (μ ν : α → ℝ) {L W E : ℝ} (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hμ : ∀ x ∈ A, Nat.Prime ((d (u x) : ℤ) * v x + s).natAbs → μ x ≤ L)
    (hν : ∀ x ∈ A, ν x ≤ W)
    (hp : (∑ x ∈ A with ¬Nat.Prime ((d (u x) : ℤ) * v x + s).natAbs, μ x) ≤ E) :
    (∑ x ∈ A, (μ x + ν x)) ≤ E + D.budget K c L W ε := by
  refine le_trans ?_ (add_le_add le_rfl (D.pattern_cost_bound K c hL hW ha hb))
  exact exceptional_tuples A (D.search K) D.component u v d s inj
    (fun x h => D.coverage (hl x h) (ho x h)) hc hs
    (fun _ _ y h => hd y fun i => (mem_filter.mp (Fintype.mem_piFinset.mp h i)).1)
    (fun _ _ => hz) μ ν hL hW hμ hν hp

omit [Fintype ι] in
/-- Estimate the extra saving in the large variable by the ratio of
ordinary Mertens products. -/
theorem saving_bound (c : ℕ) {C R t z : ℝ} (hC : 0 < C) (ht : 0 < t) (hz : 0 < z)
    (hr : R/t ≤ C/2) (hr' : R/z ≤ C/2)
    (hP : MertensAt (D.large.extra.filter (· ≤ c)) C R t)
    (hQ : MertensAt D.large.extra C R z) :
    D.saving c ≤ 6*t/z := ratio_mertens hC ht hz hr hr' hP hQ

end SieveBox

end BeyondBox.SiftTuples
