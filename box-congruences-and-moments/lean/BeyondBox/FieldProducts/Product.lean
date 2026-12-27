module

public import BeyondBox.FieldProducts.Pencils
public import BeyondBox.FieldProducts.Direct
public import BeyondBox.FieldProducts.Genus
public import BeyondBox.QuotientLift.Fields
public import Mathlib.Analysis.Complex.Basic

/-!
# Direct products counted by their own field discriminants
-/

@[expose] public section

noncomputable section

open Function Finset IntermediateField
open scoped Classical

namespace BeyondBox.FieldProducts


/-- The number of unmarked Galois fields in the chosen closure with
absolute field discriminant at most the real cutoff. -/
def number (G : Type*) [Group G] := QuotientLift.fieldCount (QuotientLift.HasGroup G)

def degree (G : Type*) : ℝ := Nat.card G

theorem degree_pos (G : Type*) [Group G] [Finite G] : 0 < degree G := by
  unfold degree
  exact_mod_cast Nat.card_pos

def delta (G : Type*) (g : ℕ) : ℝ := ((g : ℝ) - 1) / degree G

namespace Pencils

variable {J : Type*} {G : J → Type*} [Fintype J] [∀ j, Group (G j)]
  [∀ j, Finite (G j)] (P : Pencils J G)

/-- A single common choice of primitive classes and labelled fibres gives
the data for the full product counting lemma. -/
def product : ProductData J (fun _ ↦ Parameter) (fun _ ↦ Inside) Inside Absolute (∀ j, G j) where
  s := P.samples
  a₀ := P.threshold
  C := 1 / 32
  Cpos := by norm_num
  many := (primitive_inputs P.M P.a P.b P.ha P.localOK).choose_spec.1
  sep := (primitive_inputs P.M P.a P.b P.ha P.localOK).choose_spec.2
  ρ := P.joint
  composite x := fixedField (P.joint x).ker
  disc E := QuotientLift.absDisc E
  fields := QuotientLift.fields (QuotientLift.HasGroup (∀ j, G j))
  record x X hs hd := by
    have ht := field_of_quotient _ (P.joint_open x) hs
    exact QuotientLift.mem_fields.mpr ⟨ht.1, ht.2, hd⟩
  tests x hx := P.joint_tests x fun j ↦ ⟨(hx j).choose, (hx j).choose_spec.2⟩
  fibres := P.fibres
  match_twist x hx := P.match_twist x fun j ↦ ⟨(hx j).choose, (hx j).choose_spec.2⟩

/-- The two standard discriminant inputs. The coordinate bound is for one
full specialization. The tensor bound is needed only for independent fields. -/
structure Growth (gi : J → ℕ) where
  C : J → ℝ
  pos : ∀ j, 0 < C j
  coordinate : ∀ j l, ∀ x ∈ P.samples j l, Surjective (P.ρ j x) →
    (QuotientLift.absDisc (fixedField (P.ρ j x).ker) : ℝ) ≤
      C j * ((2 : ℝ) ^ l) ^ (2 * (degree (G j) + gi j - 1))
  tensor : ∀ x, Surjective (P.joint x) →
    (QuotientLift.absDisc (⨆ j, fixedField (P.ρ j (x j)).ker) : ℝ) ≤
    ∏ j, (QuotientLift.absDisc (fixedField (P.ρ j (x j)).ker) : ℝ) ^
      (degree (∀ i, G i) / degree (G j))

omit [Fintype J] in
/-- One factor meets every class even before varying the other parameters. -/
theorem onto (j : J) (l : ℕ) {x : Parameter} (hx : x ∈ P.samples j l) :
    Surjective (P.ρ j x) := by
  apply surj_of_tests
  intro g
  obtain ⟨γ, hγ⟩ := P.tests (Pi.mulSingle j g)
  obtain ⟨t, ht⟩ := hγ j l x hx
  exact ⟨t, γ, by simpa only [Pi.mulSingle_eq_same] using ht⟩

def bounds {gi : J → ℕ} (hg : ∀ j, 2 ≤ gi j) (B : P.Growth gi) :
    TensorBounds P.product where
  m := degree (∀ j, G j)
  mi j := degree (G j)
  mpos := degree_pos _
  mipos _ := degree_pos _
  δ j := delta (G j) (gi j)
  δpos j := by
    have h : 1 ≤ (gi j : ℝ) := by exact_mod_cast ((by decide : 1 ≤ 2).trans (hg j))
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (sub_nonneg.mpr h) (degree_pos _).le)
  C := B.C
  Cpos := B.pos
  disc j x := QuotientLift.absDisc (fixedField (P.ρ j x).ker)
  nonneg _ _ := Nat.cast_nonneg _
  coordinate j l _ x hx := by
    have hd := degree_pos (G j)
    have he : 2 * degree (G j) * (1 + delta (G j) (gi j)) =
        2 * (degree (G j) + gi j - 1) := by
      unfold delta
      field_simp
      ring
    rw [he]
    exact B.coordinate j l x hx (P.onto j l hx)
  tensor x _ hs := by
    have h := B.tensor x hs
    rw [← P.compositum] at h
    exact h

end Pencils

/-- The geometric genus restrictions used for direct factors. These are
the genus-one translation description, and the finite PGL₂ classification
with the trace on the vector fields in genus zero. -/
def SmallGenus (G : Type*) [Group G] (g : ℕ) : Prop :=
  (g = 1 → Group.IsSolvable G) ∧ (g = 0 → ¬ Group.IsSolvable G →
    ∃ z : ℂ, z ^ 5 = 1 ∧ z ≠ 1 ∧ ∃ q : ℚ, (q : ℂ) = 1 + z + z⁻¹)

/-- Combined paper, lines 2462–2465. The case of a nontrivial normal
abelian subgroup uses the regular-action estimate of Alberts. -/
theorem direct_density {J : Type*} [Fintype J] (G : J → Type*) [∀ i, Group (G i)]
    [∀ i, Finite (G i)] [∀ i, Nontrivial (G i)] (hJ : 2 ≤ Fintype.card J)
    (gi : J → ℕ) (g : ℕ) (hg : 2 ≤ g)
    (classification : ∀ i, SmallGenus (G i) (gi i))
    (rh : ∀ i, delta (G i) (gi i) ≤ delta (∀ j, G j) g)
    {S : ℝ → ℝ} (upper : SpecializationUpper S (1 / (degree (∀ j, G j) + g - 1)))
    (alberts : (∃ H : Subgroup (∀ j, G j), H.Normal ∧ IsMulCommutative H ∧ H ≠ ⊥) →
      ∃ a : ℝ, 0 < a ∧ a < degree (∀ j, G j) ∧ FieldLower (number (∀ j, G j)) (1 / a) 0)
    (pencils : (∀ i, 2 ≤ gi i) → ∃ P : Pencils J G, Nonempty (P.Growth gi)) :
    Proportion S (number (∀ j, G j)) 0 (Fintype.card J - 1) ∧
      ((∃ i, delta (G i) (gi i) < delta (∀ j, G j) g) →
        ∃ η > (0 : ℝ), Proportion S (number (∀ j, G j)) (-η) 0) := by
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have hg' : 2 ≤ (g : ℝ) := by exact_mod_cast hg
  by_cases h : ∃ H : Subgroup (∀ j, G j), H.Normal ∧ IsMulCommutative H ∧ H ≠ ⊥
  · have hr := direct_abelian hg' (Fintype.card J - 1) upper (alberts h)
    exact ⟨hr.1, fun _ ↦ hr.2⟩
  have hgi (i) : 2 ≤ gi i := by
    have hn := factor_nonsolvable G (fun H hH ha ↦ Classical.byContradiction
      fun he ↦ h ⟨H, hH, ha, he⟩) i
    have h₁ : gi i ≠ 1 := fun he ↦ hn ((classification i).1 he)
    have h₀ : gi i ≠ 0 := by
      intro he
      obtain ⟨z, hz, hne, q, hq⟩ := (classification i).2 he hn
      exact trace_fifth_not_rational hz hne q hq
    omega
  obtain ⟨P, ⟨B⟩⟩ := pencils hgi
  exact direct_product (P.bounds hgi B) hg' rh upper

end BeyondBox.FieldProducts
