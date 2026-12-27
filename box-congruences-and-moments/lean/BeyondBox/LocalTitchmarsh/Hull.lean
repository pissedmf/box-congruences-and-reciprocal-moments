module

public import BeyondBox.LocalTitchmarsh.Endpoints
public import BeyondBox.LocalTitchmarsh.Series
public import Mathlib.Data.Fintype.BigOperators

/-!
# The full ordered tuple space and its projections at each modulus
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

variable {ι : Type*}

def place (q : ℕ) (x : ι → ℕ) : Option ι → ℕ
  | none => q
  | some i => x i

def sides (x : Option ι → ℕ) (i : ι) := x (some i)

theorem place_sides (x : Option ι → ℕ) : place (x none) (sides x) = x := by
  funext i
  cases i <;> rfl

def inside (J : ι → Segment) (x : ι → ℕ) := ∀ i, (x i : ℝ) ∈ (J i).carrier

def lower (J : ι → Segment) (i : ι) := (J i).start

def upper (J : ι → Segment) (i : ι) := (J i).stop

/-- The subintervals may choose their own endpoint conventions. -/
abbrev Subboxes (I : ι → Segment) := {J : ι → Segment // ∀ i, (J i).carrier ⊆ (I i).carrier}

instance (I : ι → Segment) : Inhabited (Subboxes I) := ⟨⟨I, fun _ => Set.Subset.rfl⟩⟩

theorem inside_mono {I : ι → Segment} (J : Subboxes I) {x : ι → ℕ}
    (h : inside J.val x) : inside I x := fun i => J.prop i (h i)

variable [Fintype ι] {J : ι → Segment} {Ω : Finset (Option ι → ℕ)} {q : ℕ}

def realVolume (J : ι → Segment) := ∏ i, (J i).width

def lattice (a b : ι → ℕ) := Fintype.piFinset fun i => Ioc (a i) (b i)

def grid (J : ι → Segment) := lattice (lower J) (upper J)

theorem inside_iff (J : ι → Segment) (x : ι → ℕ) :
    inside J x ↔ x ∈ lattice (lower J) (upper J) := by
  simp only [inside, Segment.mem_iff, lattice, Fintype.mem_piFinset, mem_Ioc, lower, upper]

/-- The modulus is the additional coordinate indexed by none. -/
theorem sum_at_modulus
    (hΩ : ∀ x, inside J x → place q x ∈ Ω) (f : (Option ι → ℕ) → ℝ) :
    (∑ t : Ω, if t.val none = q ∧ inside J (sides t.val) then f t.val else 0) =
      ∑ x ∈ lattice (lower J) (upper J), f (place q x) := by
  rw [← sum_filter]
  refine sum_bij (fun t _ => sides t.val) ?_ ?_ ?_ ?_
  · exact fun t ht => (inside_iff J _).mp (mem_filter.mp ht).2.2
  · intro t ht u hu he
    apply Subtype.ext
    have hq := (mem_filter.mp ht).2.1.trans (mem_filter.mp hu).2.1.symm
    exact (place_sides t.val).symm.trans ((congrArg₂ place hq he).trans (place_sides u.val))
  · intro x hx
    have hi := (inside_iff J x).mpr hx
    exact ⟨⟨place q x, hΩ x hi⟩, mem_filter.mpr ⟨mem_univ _, rfl, hi⟩, rfl⟩
  · intro t ht
    have he := (mem_filter.mp ht).2.1
    rw [← he, place_sides]

def ambient (Q : ℕ) (I : ι → Segment) : Finset (Option ι → ℕ) :=
  Fintype.piFinset (fun i => match i with
    | none => Ico Q (2 * Q)
    | some j => Ioc (lower I j) (upper I j))

theorem ambient_mem {Q : ℕ} {I : ι → Segment} (t : Option ι → ℕ) :
    t ∈ ambient Q I ↔ t none ∈ Ico Q (2 * Q) ∧ inside I (sides t) := by
  rw [ambient, Fintype.mem_piFinset, inside_iff, lattice, Fintype.mem_piFinset]
  constructor
  · exact fun h => ⟨h none, fun i => h (some i)⟩
  · rintro ⟨hq, hx⟩ (_ | i)
    · exact hq
    · exact hx i

theorem ambient_cover {Q : ℕ} {I : ι → Segment} (hq : q ∈ Ico Q (2 * Q))
    (J : Subboxes I) (x : ι → ℕ) (hx : inside J.val x) : place q x ∈ ambient Q I :=
  (ambient_mem _).mpr ⟨hq, inside_mono J hx⟩

theorem positive_entry {Q : ℕ} {I : ι → Segment} (hQ : 0 < Q) {t : Option ι → ℕ}
    (ht : t ∈ ambient Q I) (i : Option ι) : 0 < t i := by
  obtain ⟨hq, hx⟩ := (ambient_mem _).mp ht
  cases i with
  | none => exact hQ.trans_le (mem_Ico.mp hq).1
  | some j => exact (Nat.zero_le _).trans_lt (((I j).mem_iff _).mp (hx j)).1

theorem prod_place (q : ℕ) (x : ι → ℕ) : ∏ i, place q x i = q * ∏ i, x i :=
  Fintype.prod_option _

theorem grid_card (J : ι → Segment) : ((grid J).card : ℝ) = ∏ i, (J i).count := by
  rw [grid, lattice, Fintype.card_piFinset, Nat.cast_prod]
  exact prod_congr rfl fun i _ => by
    rw [Nat.card_Ioc, upper, lower, Nat.cast_sub (J i).start_le_stop, Segment.count]

theorem grid_bound (J : ι → Segment) (hJ : ∀ i, 1 ≤ (J i).width) :
    ((grid J).card : ℝ) ≤ 2 ^ Fintype.card ι * realVolume J := by
  have h (i : ι) : (J i).count ≤ 2 * (J i).width := by
    linarith only [hJ i, (abs_le.mp (J i).count_width_gap).2]
  rw [grid_card]
  simpa only [prod_mul_distrib, prod_const, card_univ, realVolume] using
    prod_le_prod₀ (s := univ) (fun i _ => (J i).count_nonneg) (fun i _ => h i)

theorem ambient_sum {Q : ℕ} (I : ι → Segment) (w : (Option ι → ℕ) → ℝ) :
    (∑ t : ambient Q I, w t.val) = ∑ q ∈ Ico Q (2 * Q), ∑ x ∈ grid I, w (place q x) := by
  have he (q) (hq : q ∈ Ico Q (2 * Q)) :
      (∑ x ∈ grid I, w (place q x)) =
      ∑ t : ambient Q I, if q = t.val none then w t.val else 0 := by
    refine (sum_at_modulus (ambient_cover hq (⟨I, fun _ => Set.Subset.rfl⟩ : Subboxes I)) w).symm.trans ?_
    exact sum_congr rfl fun t _ => by simp [((ambient_mem _).mp t.prop).2, eq_comm]
  rw [sum_congr rfl he, sum_comm]
  exact sum_congr rfl fun t _ => by simp [((ambient_mem _).mp t.prop).1]

end BeyondBox.LocalTitchmarsh
