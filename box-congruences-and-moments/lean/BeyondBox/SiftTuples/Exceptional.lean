module

public import BeyondBox.SiftTuples.Saving
public import Mathlib.Data.Fintype.BigOperators

/-!
# Sieve one large factor after fixing all the others
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

variable {α β γ ι : Type*}

/-- Count by fixing an outer record, then inject each fibre into its allowed values. -/
theorem fibre_bound (A : Finset α) (B : Finset β) (f : α → β) (g : α → γ)
    (G : β → Finset γ) (inj : Function.Injective (fun x => (f x, g x)))
    (hf : ∀ x ∈ A, f x ∈ B) (hg : ∀ x ∈ A, g x ∈ G (f x))
    {M : ℝ} (hM : ∀ y ∈ B, ((G y).card : ℝ) ≤ M) :
    (A.card : ℝ) ≤ B.card * M := by
  have h : A.card = ∑ y ∈ B, (A.filter fun x => f x = y).card :=
    card_eq_sum_card_fiberwise (f := f) (t := B) (fun _ hx => hf _ hx)
  rw [h, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun y hy => le_trans ?_ (hM y hy)
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn g ?_ ?_
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    exact h₂ ▸ hg x h₁
  · intro x hx z hz e
    exact inj (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm) e)

/-- A choice of the allowed occupied bands determines the forbidden sets in
all the factors. The largest factor can also be the modulus. -/
structure PatternBox (ι : Type*) where
  large : SieveInterval
  rest : ι → SieveInterval

namespace PatternBox

variable [Fintype ι] (B : PatternBox ι)

def outer : Finset (ι → ℕ) := Fintype.piFinset fun i => (B.rest i).candidates

def bound : ℝ := ∏ i, (B.rest i).upper 1

theorem outer_bound : (B.outer.card : ℝ) ≤ B.bound := by
  rw [outer, Fintype.card_piFinset, Nat.cast_prod]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun i _ => (B.rest i).ordinary

def allowedPair (u : ι → ℕ) (v : ℕ) : Prop :=
  u ∈ B.outer ∧ v ∈ B.large.candidates

def allBound := B.bound * B.large.upper 1

def primeBound (c : ℕ) := B.bound * B.large.upper (B.large.primeSaving c)

theorem all_count (A : Finset α) (u : α → ι → ℕ) (v : α → ℕ)
    (inj : Function.Injective fun x => (u x, v x))
    (ha : ∀ x ∈ A, B.allowedPair (u x) (v x)) :
    (A.card : ℝ) ≤ B.allBound := by
  have hb := fibre_bound A B.outer u v (fun _ => B.large.candidates) inj
    (fun x h => (ha x h).1) (fun x h => (ha x h).2) (fun _ _ => B.large.ordinary)
  exact hb.trans (mul_le_mul_of_nonneg_right B.outer_bound (B.large.upper_nonneg zero_le_one))

theorem prime_count (A : Finset α) (u : α → ι → ℕ) (v : α → ℕ) (d : (ι → ℕ) → ℕ)
    (s : ℤ) (inj : Function.Injective fun x => (u x, v x))
    (ha : ∀ x ∈ A, B.allowedPair (u x) (v x))
    {c r : ℕ} (hc : 0 < c) (hs : 2 * r ≤ c)
    (hd : ∀ y ∈ B.outer, 0 < d y * s.natAbs ∧ d y * s.natAbs < 2 ^ r)
    (hsize : ∀ x ∈ A, ∀ p ∈ B.large.extra, p < ((d (u x) : ℤ) * v x + s).natAbs) :
    ((A.filter fun x => Nat.Prime ((d (u x) : ℤ) * v x + s).natAbs).card : ℝ) ≤
      B.primeBound c := by
  refine le_trans (fibre_bound _ B.outer u v (fun y => B.large.primeValues (d y) s)
    inj ?_ ?_ (fun y h => B.large.prime_count hc hs (hd y h).1 (hd y h).2)) ?_
  · exact fun x h => (ha x (mem_filter.mp h).1).1
  · intro x h
    obtain ⟨hx,hp⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(ha x hx).2,hp,hsize x hx⟩
  · exact mul_le_mul_of_nonneg_right B.outer_bound
      (B.large.upper_nonneg (B.large.primeSaving_pos c).le)

end PatternBox

end BeyondBox.SiftTuples

/-!
# Exceptional tuples by a cover of admissible occupancy patterns
-/

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

variable {α κ ι : Type*}

theorem cover_count (D : Finset α) (T : Finset κ) (C : κ → α → Prop)
    (hc : ∀ x ∈ D, ∃ t ∈ T, C t x) {B : κ → ℝ}
    (hb : ∀ t ∈ T, ((D.filter (C t)).card : ℝ) ≤ B t) :
    (D.card : ℝ) ≤ ∑ t ∈ T, B t := by
  refine le_trans ?_ (sum_le_sum hb)
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  have he : (D.card : ℝ) = ∑ _x ∈ D, (1:ℝ) := by simp
  rw [he]
  refine sum_le_sum fun x h => ?_
  obtain ⟨t, ht, hx⟩ := hc x h
  exact le_trans (by rw [ite_eq_left hx]) (single_le_sum
    (f := fun u => if C u x then (1:ℝ) else 0) (fun _ _ => by positivity) ht)

/-- Prime powers are charged just once, outside the occupancy-pattern cover. -/
theorem separate_powers (D : Finset α) (P : α → Prop) (μ ν : α → ℝ)
    {L W N A E : ℝ} (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hμ : ∀ x ∈ D, P x → μ x ≤ L) (hν : ∀ x ∈ D, ν x ≤ W)
    (hp : (∑ x ∈ D with ¬P x, μ x) ≤ E)
    (hn : ((D.filter P).card : ℝ) ≤ N) (ha : (D.card : ℝ) ≤ A) :
    (∑ x ∈ D, (μ x + ν x)) ≤ E + L * N + W * A := by
  have hm : (∑ x ∈ D with P x, μ x) ≤ L * N := by
    refine le_trans (sum_le_sum fun x h => hμ x (mem_filter.mp h).1 (mem_filter.mp h).2) ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hn hL
  have hv : (∑ x ∈ D, ν x) ≤ W * A := by
    refine le_trans (sum_le_sum hν) ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left ha hW
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not D P μ]
  linarith

variable [Fintype ι]

def patternCost (T : Finset κ) (B : κ → PatternBox ι) (L W : ℝ) (c : ℕ) : ℝ :=
  L * (∑ t ∈ T, (B t).primeBound c) + W * (∑ t ∈ T, (B t).allBound)

/-- The double-failure mass. The pattern cover needs only the coordinate and
band restrictions. The saving for an affine prime value is proved inside. -/
theorem exceptional_tuples
    (D : Finset α) (T : Finset κ) (B : κ → PatternBox ι)
    (u : α → ι → ℕ) (v : α → ℕ) (d : (ι → ℕ) → ℕ) (s : ℤ)
    (inj : Function.Injective fun x => (u x, v x))
    (hcvr : ∀ x ∈ D, ∃ t ∈ T, (B t).allowedPair (u x) (v x))
    {c r : ℕ} (hc : 0 < c) (hs : 2 * r ≤ c)
    (hd : ∀ t ∈ T, ∀ y ∈ (B t).outer,
      0 < d y * s.natAbs ∧ d y * s.natAbs < 2 ^ r)
    (hz : ∀ t ∈ T, ∀ x ∈ D, ∀ p ∈ (B t).large.extra,
      p < ((d (u x) : ℤ) * v x + s).natAbs)
    (μ ν : α → ℝ) {L W E : ℝ} (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hμ : ∀ x ∈ D, Nat.Prime ((d (u x) : ℤ) * v x + s).natAbs → μ x ≤ L)
    (hν : ∀ x ∈ D, ν x ≤ W)
    (hp : (∑ x ∈ D with ¬Nat.Prime ((d (u x) : ℤ) * v x + s).natAbs, μ x) ≤ E) :
    (∑ x ∈ D, (μ x + ν x)) ≤ E + patternCost T B L W c := by
  let P (x : α) := Nat.Prime ((d (u x) : ℤ) * v x + s).natAbs
  let A (t : κ) (x : α) := (B t).allowedPair (u x) (v x)
  have hbase : (D.card : ℝ) ≤ ∑ t ∈ T, (B t).allBound := by
    refine cover_count D T A hcvr fun t _ => ?_
    exact (B t).all_count _ u v inj fun _ h => (mem_filter.mp h).2
  have hpr : ((D.filter P).card : ℝ) ≤ ∑ t ∈ T, (B t).primeBound c := by
    refine cover_count (D.filter P) T A (fun x h => hcvr x (mem_filter.mp h).1) fun t ht => ?_
    have hx := (B t).prime_count (D.filter (A t)) u v d s inj
      (fun _ h => (mem_filter.mp h).2) hc hs (hd t ht) (fun x h => hz t ht x (mem_filter.mp h).1)
    simpa only [filter_filter, and_assoc, and_comm, and_left_comm, P] using hx
  rw [patternCost, ← add_assoc]
  refine separate_powers D P μ ν hL hW hμ hν ?_ ?_ hbase
  · refine le_trans (le_of_eq ?_) hp
    apply sum_congr _ (fun _ _ => rfl)
    ext x
    simp only [mem_filter, P]
  · refine le_trans (le_of_eq ?_) hpr
    congr 2
    ext x
    simp only [mem_filter]

end BeyondBox.SiftTuples
