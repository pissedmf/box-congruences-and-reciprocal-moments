module

public import BeyondBox.TwistKummer.Multiplicity
public import BeyondBox.TwistKummer.Finite

/-!
# The actual cutoff sets and their supported images
-/

@[expose] public section

noncomputable section

open Finset Filter Real BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.TwistKummer

open BeyondBox.GranvilleTwists

variable {E I : Type*} [AddCommGroup E] [Fintype I] {A B : ℤ}
  {canonical : ℤ → ℚ → ℚ → ℝ} {e : Evaluation E} {pairs : Datum → Prop}

def Search (e : Evaluation E) (positive : Bool) (canonical : ℤ → ℚ → ℚ → ℝ)
    (c X : ℝ) (P : Points (cubic A B) I) : Prop :=
  Valid e positive P ∧ |(P.d:ℝ)| ≤ X ∧
    ∀ i, canonical P.d (P.x i) (P.y i) ≤ c * log X

theorem search_finite (I : Type*) [Fintype I] (e : Evaluation E) (positive : Bool)
    (hh : HeightComparison A B canonical) (c X : ℝ) :
    {P : Points (cubic A B) I | Search e positive canonical c X P}.Finite := by
  obtain ⟨C, _, h⟩ := hh
  refine (finite_within (f := cubic A B) (I := I) (2*c*log X+C)).subset ?_
  intro p hp i
  exact (h p.d p.squarefree _ _ (p.nz i) (p.on_twist i)).trans (by linarith only [hp.2.2 i])

/-- All ordered independent tuples passing the two original cutoffs.
A nonzero squarefree twist is already part of the data of a tuple. -/
def candidates (I : Type*) [Fintype I] (e : Evaluation E) (positive : Bool)
    (hh : HeightComparison A B canonical) (c X : ℝ) : Finset (Points (cubic A B) I) :=
  (search_finite I e positive hh c X).toFinset

theorem mem_candidates {positive : Bool} {hh : HeightComparison A B canonical}
    {c X : ℝ} {P : Points (cubic A B) I} :
    P ∈ candidates I e positive hh c X ↔ Search e positive canonical c X P :=
  (search_finite I e positive hh c X).mem_toFinset

theorem tests (I : Type*) [Fintype I] (e : Evaluation E) (positive : Bool)
    (hh : HeightComparison A B canonical) (c : ℝ) :
    Tests e positive canonical c (candidates I e positive hh c) := by
  filter_upwards with X
  intro P hp
  exact ⟨(mem_candidates.mp hp).1, (mem_candidates.mp hp).2.2⟩

theorem twists [Nonempty I] (G : Geometry pairs A B I e) (hv : Truncated pairs)
    (positive : Bool) (hh : HeightComparison A B canonical) {c : ℝ} (hc : 0 < c) :
    Supported (fun X ↦ (candidates I e positive hh c X).image Points.d)
      (fun t : Admissible e (cubic A B) I positive ↦ fun X ↦
        ((candidates I e positive hh c X).filter (Uses t)).image Points.d) :=
  support_twists G hv hc hh (tests I e positive hh c)

theorem ordered_pairs (G : Geometry pairs A B Unit e) (hv : Truncated pairs)
    (positive : Bool) (hh : HeightComparison A B canonical) {c : ℝ} (hc : 0 < c) :
    Supported (candidates Unit e positive hh c)
      (fun t : Admissible e (cubic A B) Unit positive ↦ fun X ↦
        (candidates Unit e positive hh c X).filter (Uses t)) :=
  support_pairs G hv hc hh (tests Unit e positive hh c)

theorem parameter_bound {positive : Bool} (t : Admissible e (cubic A B) I positive)
    (hh : HeightComparison A B canonical) (c X : ℝ) (V : Finset ℚ)
    (hV : ∀ x : ℚ, let F := t.val.model.binary.value x.num x.den
      F ≠ 0 → |(kernel F:ℝ)| ≤ X → x ∈ V) :
    ((candidates I e positive hh c X).filter (Uses t)).card ≤ 2 * V.card := by
  refine t.val.card_le_twice _ _ ?_
  intro p hp x hn hd
  exact hV x hn (hd ▸ (mem_candidates.mp hp).2.1)

end BeyondBox.TwistKummer
