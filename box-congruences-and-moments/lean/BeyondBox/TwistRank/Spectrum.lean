module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# The exponent from genera and degrees of admissible tuples
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistRank

/-- Only the two integer invariants of a tuple enter the exponent.
The inequalities are the inputs from the Jacobian dimension bound
and from the exclusion of degree-one maps to a genus-one curve. -/
structure Shape (r : ℕ) where
  genus : ℕ
  degree : ℕ
  rank_le : r ≤ genus
  two_le : 2 ≤ degree

variable {T : Type*} {r : ℕ} {c : ℝ}

def Shape.rate (s : Shape r) (c : ℝ) : ℝ :=
  min (1 / (s.genus + 1 : ℝ)) (4 * c / s.degree)

theorem Shape.degree_pos (s : Shape r) : 0 < (s.degree : ℝ) := by
  exact_mod_cast (show 0 < s.degree by have := s.two_le; omega)

theorem Shape.rate_pos (s : Shape r) (hc : 0 < c) : 0 < s.rate c := by
  have := s.degree_pos
  unfold rate
  positivity

theorem Shape.rate_le (s : Shape r) (hc : 0 < c) {k : ℕ} (hk : 0 < k)
    (hkg : k ≤ s.genus + 1) : s.rate c ≤ min (2 * c) (1 / (k : ℝ)) := by
  have hd := s.degree_pos
  have hd' : (2 : ℝ) ≤ s.degree := by exact_mod_cast s.two_le
  refine le_min ((min_le_right _ _).trans ?_) ((min_le_left _ _).trans ?_)
  · rw [div_le_iff₀ hd]
    nlinarith
  · exact one_div_le_one_div_of_le (by exact_mod_cast hk) (by exact_mod_cast hkg)

/-- Empty families give zero. The supremum is attained in every nonempty family. -/
def beta (S : T → Shape r) (c : ℝ) : ℝ :=
  sSup (insert 0 (Set.range fun t => (S t).rate c))

theorem beta_empty (S : T → Shape r) [IsEmpty T] : beta S c = 0 := by
  apply IsGreatest.csSup_eq
  refine ⟨Or.inl rfl, ?_⟩
  rintro _ (rfl | ⟨t, -⟩)
  · exact le_rfl
  · exact isEmptyElim t

theorem exists_max_rate (S : T → Shape r) (hc : 0 < c) (t₀ : T) :
    ∃ t : T, ∀ u : T, (S u).rate c ≤ (S t).rate c := by
  let b := (S t₀).rate c
  have hb : 0 < b := (S t₀).rate_pos hc
  obtain ⟨G, hG⟩ := exists_nat_gt (1 / b)
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * c / b)
  let rate : ℕ × ℕ → ℝ := fun w => min (1 / (w.1 + 1 : ℝ)) (4 * c / w.2)
  let f : T → ℕ × ℕ := fun t => ((S t).genus, (S t).degree)
  let P := ((range G) ×ˢ (range M)).filter (· ∈ Set.range f)
  have keep (t : T) (h : b ≤ (S t).rate c) : f t ∈ P := by
    obtain ⟨hg, hm⟩ := le_min_iff.mp h
    rw [le_div_iff₀ (by positivity)] at hg
    rw [le_div_iff₀ (S t).degree_pos] at hm
    rw [div_lt_iff₀ hb] at hG hM
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, ⟨t,rfl⟩⟩
    · change (S t).genus < G
      by_contra! h'
      have : (G : ℝ) ≤ (S t).genus := by exact_mod_cast h'
      nlinarith
    · change (S t).degree < M
      by_contra! h'
      have : (M : ℝ) ≤ (S t).degree := by exact_mod_cast h'
      nlinarith
  obtain ⟨w, hw, h⟩ := P.exists_max_image rate ⟨_, keep t₀ le_rfl⟩
  obtain ⟨t, rfl⟩ := (mem_filter.mp hw).2
  refine ⟨t, fun u => ?_⟩
  rcases le_total b ((S u).rate c) with hu | hu
  · exact h _ (keep u hu)
  · exact hu.trans (h _ (keep t₀ le_rfl))

theorem beta_of_max (S : T → Shape r) (hc : 0 < c) (t : T)
    (h : ∀ u, (S u).rate c ≤ (S t).rate c) : beta S c = (S t).rate c := by
  apply IsGreatest.csSup_eq
  refine ⟨Or.inr ⟨t, rfl⟩, ?_⟩
  rintro _ (rfl | ⟨u, rfl⟩)
  · exact ((S t).rate_pos hc).le
  · exact h u

theorem beta_attained (S : T → Shape r) (hc : 0 < c) (t₀ : T) :
    ∃ t : T, beta S c = (S t).rate c ∧ ∀ u, (S u).rate c ≤ (S t).rate c := by
  obtain ⟨t, h⟩ := exists_max_rate S hc t₀
  exact ⟨t, beta_of_max S hc t h, h⟩

theorem beta_pos_iff (S : T → Shape r) (hc : 0 < c) :
    0 < beta S c ↔ Nonempty T := by
  constructor
  · intro h
    by_contra! he
    rw [beta_empty] at h
    exact lt_irrefl _ h
  · rintro ⟨t⟩
    obtain ⟨u, h, -⟩ := beta_attained S hc t
    rw [h]
    exact (S u).rate_pos hc

theorem beta_large_height (S : T → Shape r) (t₀ : T) :
    ∃ t : T, (∀ u, (S t).genus ≤ (S u).genus) ∧
      ∀ c : ℝ, (S t).degree / (4 * ((S t).genus + 1 : ℝ)) ≤ c →
        beta S c = 1 / ((S t).genus + 1 : ℝ) := by
  have ex : ∃ n : ℕ, ∃ t : T, (S t).genus = n := ⟨_, t₀, rfl⟩
  obtain ⟨t, ht⟩ := Nat.find_spec ex
  have hmin (u : T) : (S t).genus ≤ (S u).genus := ht.le.trans (Nat.find_min' ex ⟨u, rfl⟩)
  refine ⟨t, hmin, fun c hc => ?_⟩
  have hd := (S t).degree_pos
  have hc' : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hr : (S t).rate c = 1 / ((S t).genus + 1 : ℝ) := by
    apply min_eq_left
    rw [div_le_div_iff₀ (by positivity) hd]
    rw [div_le_iff₀ (by positivity)] at hc
    linarith
  refine (beta_of_max S hc' t ?_).trans hr
  intro u
  rw [hr]
  exact (min_le_left _ _).trans (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (by exact_mod_cast hmin u) _))

end BeyondBox.TwistRank
