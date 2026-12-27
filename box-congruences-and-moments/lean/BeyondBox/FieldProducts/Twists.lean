module

public import BeyondBox.FieldProducts.Dyadic
public import BeyondBox.FieldProducts.ClassTests

/-!
# Multiplicity of composita from one-parameter specializations
-/

@[expose] public section

noncomputable section

open Finset Function Filter Real
open scoped Classical

namespace BeyondBox.FieldProducts

variable {J : Type*} [Fintype J] {A K : J → Type*} {E Γ G : Type*}
  [Group Γ] [Group G] [Finite G]

/-- A fixed compositum has few subfields of the specified kind. For each
possible subfield, the images of rational points from the finitely many
twists bound the parameter fibre. -/
structure TwistFibres (J : Type*) (A K : J → Type*) (E : Type*) where
  subfields : ∀ j, E → Finset (K j)
  twists : ∀ j, K j → Finset (Finset (A j))
  L : ℕ
  Lpos : 0 < L
  sub_bound : ∀ j e, (subfields j e).card ≤ L
  twist_bound : ∀ j k, (twists j k).card ≤ L
  point_bound : ∀ j k t, t ∈ twists j k → t.card ≤ L

namespace TwistFibres

variable (d : TwistFibres J A K E)

/-- Candidates in a single factor for the parameters of a given compositum. -/
def candidates (j : J) (e : E) : Finset (A j) :=
  (d.subfields j e).biUnion fun k ↦ (d.twists j k).biUnion id

omit [Fintype J] in
theorem card_candidates (j : J) (e : E) : (d.candidates j e).card ≤ d.L ^ 3 := by
  unfold candidates
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _k ∈ d.subfields j e, d.L * d.L := by
      refine sum_le_sum fun k _ ↦ card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _t ∈ d.twists j k, d.L := sum_le_sum fun t ht ↦ d.point_bound j k t ht
        _ ≤ _ := by
          rw [sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (d.twist_bound _ _)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, show d.L ^ 3 = d.L * (d.L * d.L) by ring]
      exact Nat.mul_le_mul_right _ (d.sub_bound _ _)

end TwistFibres

/-- The arithmetic data for the product construction. The only input about
local images is a class test. The candidates arise from bounded subfield
lists and twist fibres, with no bound assumed for the number of tuples. -/
structure ProductData (J : Type*) (A K : J → Type*) (E Γ G : Type*)
    [Group Γ] [Group G] where
  s : ∀ j, ℕ → Finset (A j)
  a₀ : ℕ
  C : ℝ
  Cpos : 0 < C
  many : ∀ j a, a₀ ≤ a → C * ((2 : ℝ) ^ a) ^ (2 : ℝ) ≤ ((s j a).card : ℝ)
  sep : ∀ j a b, a₀ ≤ a → a₀ ≤ b → a ≠ b → Disjoint (s j a) (s j b)
  ρ : (∀ j, A j) → Γ →* G
  composite : (∀ j, A j) → E
  disc : E → ℝ
  fields : ℝ → Finset E
  record : ∀ x X, Surjective (ρ x) → disc (composite x) ≤ X → composite x ∈ fields X
  tests : ∀ x : (∀ j, A j), (∀ j, ∃ a, a₀ ≤ a ∧ x j ∈ s j a) →
    ∀ g : G, ∃ (t : G) (γ : Γ), ρ x γ = t⁻¹ * g * t
  fibres : TwistFibres J A K E
  match_twist : ∀ x : (∀ j, A j), (∀ j, ∃ a, a₀ ≤ a ∧ x j ∈ s j a) → Surjective (ρ x) →
    ∀ j, ∃ k ∈ fibres.subfields j (composite x), ∃ t ∈ fibres.twists j k, x j ∈ t

namespace ProductData

variable (d : ProductData J A K E Γ G)

def admissible (x : ∀ j, A j) : Prop := ∀ j, ∃ a, d.a₀ ≤ a ∧ x j ∈ d.s j a

def multiplicity : ℕ := (d.fibres.L ^ 3) ^ Fintype.card J

omit [Finite G] in
theorem mult_pos : 0 < d.multiplicity :=
  pow_pos (pow_pos d.fibres.Lpos _) _

/-- A counting lemma valid simultaneously across all dyadic scales. -/
theorem count {X : ℝ} (s : Finset (∀ j, A j))
    (hs : ∀ x ∈ s, d.admissible x ∧ d.disc (d.composite x) ≤ X) :
    (s.card : ℝ) ≤ d.multiplicity * ((d.fields X).card : ℝ) := by
  have hs' (x) (hx : x ∈ s) : Surjective (d.ρ x) :=
    surj_of_tests (d.ρ x) (d.tests x (hs x hx).1)
  have hm (x) (hx : x ∈ s) : d.composite x ∈ d.fields X :=
    d.record x X (hs' x hx) (hs x hx).2
  suffices h : s.card ≤ d.multiplicity * (d.fields X).card by exact_mod_cast h
  refine card_le_mul_card_image_of_maps_to hm _ fun e _ ↦ ?_
  let b := Fintype.piFinset fun j ↦ d.fibres.candidates j e
  have hsub : s.filter (fun x ↦ d.composite x = e) ⊆ b := by
    intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    refine Fintype.mem_piFinset.mpr fun j ↦ ?_
    obtain ⟨k, hk, t, ht, hxt⟩ := d.match_twist x (hs x hx).1 (hs' x hx) j
    rw [he] at hk
    exact mem_biUnion.mpr ⟨k, hk, mem_biUnion.mpr ⟨t, ht, hxt⟩⟩
  apply (card_le_card hsub).trans
  unfold b multiplicity
  rw [Fintype.card_piFinset, ← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun j _ ↦ d.fibres.card_candidates j e

end ProductData

end BeyondBox.FieldProducts
