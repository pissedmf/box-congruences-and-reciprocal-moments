module

public import BeyondBox.LocalTitchmarsh.Observation
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Reading all small valuations, signs and subbox membership from one deletion
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

/-- The three consecutive cells cut out by any subinterval, including singletons
and arbitrary choices of open or closed endpoints. -/
def cell (I : Set ℝ) (x : ℝ) : Fin 3 :=
  if ∀ z ∈ I, x < z then 0 else if ∀ z ∈ I, z < x then 2 else 1

theorem cell_mono (I : Set ℝ) : Monotone (cell I) := by
  intro x y h
  have hl : (∀ z ∈ I, y < z) → ∀ z ∈ I, x < z :=
    fun p z hz => lt_of_le_of_lt h (p z hz)
  have hr : (∀ z ∈ I, z < x) → ∀ z ∈ I, z < y :=
    fun p z hz => lt_of_lt_of_le (p z hz) h
  unfold cell
  split_ifs <;> first | decide | exact False.elim (by solve_by_elim)

theorem cell_interval (I : Set ℝ) (c : Fin 3) :
    Set.OrdConnected {x | cell I x = c} := by
  refine Set.ordConnected_def.mpr fun x hx y hy z hz => ?_
  change cell I x = c at hx
  change cell I y = c at hy
  exact le_antisymm ((cell_mono I hz.2).trans_eq hy) (hx.symm.trans_le (cell_mono I hz.1))

theorem cell_member {I : Set ℝ} (hI : Set.OrdConnected I) (x : ℝ) :
    cell I x = 1 ↔ x ∈ I := by
  constructor
  · intro hx
    unfold cell at hx
    split_ifs at hx with hl hr
    · exact ((by decide : (0 : Fin 3) ≠ 1) hx).elim
    · exact ((by decide : (2 : Fin 3) ≠ 1) hx).elim
    · simp only [not_forall, not_lt] at hl hr
      obtain ⟨a, ha, hax⟩ := hl
      obtain ⟨b, hb, hxb⟩ := hr
      exact Set.ordConnected_def.mp hI ha hb ⟨hax, hxb⟩
  · intro hx
    have hl : ¬∀ z ∈ I, x < z := fun h => lt_irrefl _ (h x hx)
    have hr : ¬∀ z ∈ I, z < x := fun h => lt_irrefl _ (h x hx)
    simp [cell, hl, hr]

variable {ι : Type*}

/-- The portion of a successful record needed for the joint law. -/
structure Erasure (ι : Type*) where
  q : ℕ
  chosen : ι
  residual : ι → ℕ
  index : Fin 3

/-- Simultaneous small-prime valuations and Liouville signs. -/
def labelAt (P : Finset ℕ) (x : ι → ℕ) : (ι → P → ℕ) × (ι → ℤ) :=
  (fun i p => (x i).factorization p, fun i => (-1) ^ (x i).primeFactorsList.length)

/-- Which tuples can have this record? Only the selected coordinate can change. -/
structure Fits (P : Finset ℕ) (l q : ℕ) (I : ι → Set ℝ) (x : ι → ℕ)
    (r : Erasure ι) : Prop where
  modulus : r.q = q
  exact_other : ∀ i, i ≠ r.chosen → r.residual i = x i
  selected : ∃ m : ℕ, m ≠ 0 ∧ r.residual r.chosen ≠ 0 ∧
    x r.chosen = r.residual r.chosen * m ∧ m.primeFactorsList.length = l ∧
    ∀ p ∈ P, ¬p ∣ m
  index : r.index = cell (I r.chosen) (x r.chosen)

/-- Reinsert only the number of deleted primes into the chosen sign. -/
def Erasure.label (r : Erasure ι) (P : Finset ℕ) (l : ℕ) : (ι → P → ℕ) × (ι → ℤ) :=
  (fun i p => (r.residual i).factorization p,
    fun i => (-1) ^ ((r.residual i).primeFactorsList.length + if i = r.chosen then l else 0))

variable {P : Finset ℕ} {l q : ℕ} {I : ι → Set ℝ} {x : ι → ℕ} {r : Erasure ι}

theorem Fits.read_label (h : Fits P l q I x r) : r.label P l = labelAt P x := by
  obtain ⟨m, hm, hu, he, hl, hp⟩ := h.selected
  apply Prod.ext
  · funext i p
    by_cases hi : i = r.chosen
    · subst i
      simp [Erasure.label, labelAt, he, Nat.factorization_mul hu hm,
        Nat.factorization_eq_zero_of_not_dvd (hp _ p.prop)]
    · simp [Erasure.label, labelAt, h.exact_other i hi]
  · funext i
    by_cases hi : i = r.chosen
    · subst i
      simp [Erasure.label, labelAt, he, (Nat.perm_primeFactorsList_mul hu hm).length_eq, hl]
    · simp [Erasure.label, labelAt, hi, h.exact_other i hi]

def Erasure.inside (r : Erasure ι) (J : ι → Set ℝ) : Prop :=
  r.index = 1 ∧ ∀ i, i ≠ r.chosen → (r.residual i : ℝ) ∈ J i

theorem Fits.read_box (h : Fits P l q I x r) (hI : ∀ i, Set.OrdConnected (I i)) :
    r.inside I ↔ ∀ i, (x i : ℝ) ∈ I i := by
  rw [Erasure.inside, h.index, cell_member (hI _)]
  constructor
  · rintro ⟨hc, ho⟩ i
    by_cases hi : i = r.chosen
    · exact hi.symm ▸ hc
    · rw [← h.exact_other i hi]
      exact ho i hi
  · exact fun hx => ⟨hx _, fun i hi => by rw [h.exact_other i hi]; exact hx _⟩

/-- One decoder handles every atom, regardless of the number of primes being observed. -/
theorem readable {α β : Type*} (m : α → ℕ) (a : α → ι → ℕ) (J : ℕ → ι → Set ℝ)
    (hJ : ∀ n i, Set.OrdConnected (J n i)) (K : α → β → ℝ) (profile : β → Erasure ι)
    (h : ∀ t b, K t b ≠ 0 → Fits P l (m t) (J (m t)) (a t) (profile b)) :
    ∃ decode : β → Option (ℕ × ((ι → P → ℕ) × (ι → ℤ))),
      ∀ t b, K t b ≠ 0 → decode b = observe m
        (fun n t => ∀ i, (a t i : ℝ) ∈ J n i) (fun t => labelAt P (a t)) t := by
  refine ⟨fun b => if (profile b).inside (J (profile b).q) then
    some ((profile b).q, (profile b).label P l) else none, ?_⟩
  intro t b ht
  have hf := h t b ht
  simp only [observe, hf.modulus, hf.read_label, hf.read_box (hJ _)]

end BeyondBox.LocalTitchmarsh
