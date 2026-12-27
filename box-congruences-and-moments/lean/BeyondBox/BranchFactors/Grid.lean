module

public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Positivity

/-!
# A Cartesian open set and a bounded supply of auxiliary primes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.BranchFactors

variable {τ : Type*} {s d m : ℕ}

/-- A parametrization of an affine chart. The cardinal bound allows a
bounded number of representatives, including both choices of signs. -/
structure Chart (τ : Type*) where
  coord : τ → ℚ
  mult : ℕ
  bound : ∀ S : Finset τ, S.card ≤ mult * (S.image coord).card

def width (P : MvPolynomial (Fin s) ℚ) := univ.sup P.degreeOf

theorem Chart.select (C : Chart τ) {P : MvPolynomial (Fin s) ℚ} (hp : P ≠ 0)
    {S : Finset τ} (hs : C.mult * width P < S.card) :
    ∃ x : Fin s → τ, (∀ i, x i ∈ S) ∧ MvPolynomial.eval (C.coord ∘ x) P ≠ 0 := by
  by_contra! h
  apply hp
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P (fun _ => S.image C.coord)
  · intro i
    have ht : width P < (S.image C.coord).card := by
      by_contra! he
      exact not_le.mpr hs ((C.bound S).trans (Nat.mul_le_mul_left _ he))
    exact (le_sup (f := P.degreeOf) (mem_univ i)).trans_lt ht
  · intro y hy
    choose x hx hxy using fun i => mem_image.mp (hy i)
    rw [show y = C.coord ∘ x by exact (funext hxy).symm]
    exact h x hx

/-- Bertrand in consecutive dyadic intervals supplies any fixed number of
distinct primes. The bigger constant in the radius is harmless. -/
theorem prime_batch (m : ℕ) (hm : m ≠ 0) (d : ℕ) :
    ∃ S : Finset ℕ, S.card = d ∧ ∀ p ∈ S, p.Prime ∧ m < p ∧ p ≤ 2 ^ d * m := by
  induction d with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ d ih =>
    obtain ⟨S,hs,hh⟩ := ih
    obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ d * m) (by positivity)
    have hn : p ∉ S := fun h => not_le.mpr hl (hh p h).2.2
    refine ⟨insert p S,by rw [card_insert_of_notMem hn,hs],?_⟩
    intro q hq
    rw [pow_succ',mul_assoc]
    rcases mem_insert.mp hq with rfl|hq
    · exact ⟨hp,lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) hl,hu⟩
    · obtain ⟨h₁,h₂,h₃⟩ := hh q hq
      exact ⟨h₁,h₂,h₃.trans (Nat.le_mul_of_pos_left _ (by decide))⟩

/-- The product obstruction to reducing into the branch divisor at every prime. -/
theorem prime_avoid {S : Finset ℕ} {N : ℕ} (hN : 0 < N)
    (hp : ∀ p ∈ S, p.Prime) (hm : ∀ p ∈ S, m ≤ p) (hu : N < m ^ S.card) :
    ∃ p ∈ S, ¬p ∣ N := by
  by_contra! h
  have hS : S ⊆ N.primeFactors := fun p hq =>
    Nat.mem_primeFactors.mpr ⟨hp p hq,h p hq,hN.ne'⟩
  have hd : ∏ p ∈ S, p ∣ N :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ hS) N.prod_primeFactors_dvd
  have hlo : m ^ S.card ≤ ∏ p ∈ S, p := by
    rw [← prod_const]
    exact prod_le_prod hm
  exact not_le.mpr hu (hlo.trans (Nat.le_of_dvd hN hd))

/-- Reduction into one of the auxiliary primes costs at most the sum of the
numbers of residues of those primes. Each individual residue cannot support
a full Cartesian product inside the exceptional locus. -/
theorem Chart.card_bound (C : Chart τ) {P : MvPolynomial (Fin s) ℚ} (hp : P ≠ 0)
    (S : Finset τ) (B : Finset ℕ) (F : τ → ℕ) (red : ℕ → τ → ℕ)
    (hr : ∀ p t, red p t ≤ p) (avoid : ∀ t ∈ S, ∃ p ∈ B, ¬p ∣ F t)
    {u : ℕ} (hu : ∀ p ∈ B, p ≤ u)
    (exclude : ∀ (x : Fin s → τ), MvPolynomial.eval (C.coord ∘ x) P ≠ 0 →
      (∀ i, x i ∈ S) → ∀ p ∈ B, (∀ i, ¬p ∣ F (x i)) →
      (∀ i j, red p (x i) = red p (x j)) → False) :
    S.card ≤ B.card * ((u+1) * (C.mult * width P)) := by
  let bucket (p r : ℕ) := S.filter fun t => ¬p ∣ F t ∧ red p t = r
  have hb : ∀ p ∈ B, ∀ r, (bucket p r).card ≤ C.mult * width P := by
    intro p h r
    by_contra! hl
    obtain ⟨x,hx,he⟩ := C.select hp hl
    have hh := fun i => mem_filter.mp (hx i)
    exact exclude x he (fun i => (hh i).1) p h (fun i => (hh i).2.1)
      (fun i j => (hh i).2.2.trans (hh j).2.2.symm)
  have hS : S ⊆ B.biUnion (fun p => (range (u+1)).biUnion (bucket p)) := by
    intro t ht
    obtain ⟨p,hp',ha⟩ := avoid t ht
    exact mem_biUnion.mpr ⟨p,hp',mem_biUnion.mpr ⟨red p t,
      mem_range.mpr (Nat.lt_succ_of_le ((hr p t).trans (hu p hp'))),
      mem_filter.mpr ⟨ht,ha,rfl⟩⟩⟩
  refine le_trans ((card_le_card hS).trans card_biUnion_le) ?_
  rw [← smul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp' => card_biUnion_le.trans ?_
  simpa using sum_le_sum (s := range (u+1)) (fun r _ => hb p hp' r)

end BeyondBox.BranchFactors
