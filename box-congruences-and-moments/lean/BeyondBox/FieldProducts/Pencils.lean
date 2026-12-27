module

public import BeyondBox.FieldProducts.Deck
public import BeyondBox.FieldProducts.Primitive

/-!
# Independent local specialization pencils
-/

@[expose] public section

noncomputable section

open Function Finset IntermediateField
open scoped Classical

namespace BeyondBox.FieldProducts


abbrev Parameter := ℕ × ℕ

/-- Separate local conditions on the factors, all using the same chosen
Frobenius elements in the absolute Galois group. -/
structure Pencils (J : Type*) (G : J → Type*) [∀ j, Group (G j)] where
  M : J → ℕ
  a : J → ℕ
  b : J → ℕ
  ha : ∀ j, a j < M j
  localOK : ∀ j, ∀ p : ℕ, p.Prime → p ∣ M j → p ∣ a j → ¬p ∣ b j
  ρ : ∀ j, Parameter → Absolute →* G j
  opened : ∀ j x, IsOpen ((ρ j x).ker : Set Absolute)
  tests : ∀ g : (∀ j, G j), ∃ γ : Absolute, ∀ j (l : ℕ),
    ∀ x ∈ primitiveBox (M j) (2 ^ l) (a j) (b j),
      ∃ t : G j, ρ j x γ = t⁻¹ * g j * t
  deck : ∀ j, Deck (G j)
  fibre : ∀ j (l : ℕ), ∀ x ∈ primitiveBox (M j) (2 ^ l) (a j) (b j),
    ∃ z, (deck j).base z = x ∧ ∀ γ, (deck j).left γ z = (deck j).right z (ρ j x γ)

namespace Pencils

variable {J : Type*} {G : J → Type*} [∀ j, Group (G j)] (P : Pencils J G)

def samples (j : J) (l : ℕ) := primitiveBox (P.M j) (2 ^ l) (P.a j) (P.b j)

def joint (x : J → Parameter) : Absolute →* (∀ j, G j) where
  toFun γ j := P.ρ j (x j) γ
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _

theorem joint_kernel (x : J → Parameter) :
    (P.joint x).ker = ⨅ j, (P.ρ j (x j)).ker := by
  ext γ
  rw [Subgroup.mem_iInf, MonoidHom.mem_ker, funext_iff]
  exact Iff.rfl

theorem joint_tests (x : J → Parameter) (hx : ∀ j, ∃ l, x j ∈ P.samples j l)
    (g : ∀ j, G j) :
    ∃ t : (∀ j, G j), ∃ γ, P.joint x γ = t⁻¹ * g * t := by
  obtain ⟨γ, hγ⟩ := P.tests g
  have h (j) : ∃ t : G j, P.ρ j (x j) γ = t⁻¹ * g j * t := by
    obtain ⟨l, hl⟩ := hx j
    exact hγ j l _ hl
  choose t ht using h
  exact ⟨t, γ, funext ht⟩

theorem factor_onto (x : J → Parameter) (hs : Surjective (P.joint x))
    (j : J) : Surjective (P.ρ j (x j)) := by
  intro g
  obtain ⟨γ, he⟩ := hs (Pi.mulSingle j g)
  exact ⟨γ, (congrFun he j).trans (Pi.mulSingle_eq_same _ _)⟩

/-- The field of the joint representation really is the compositum. -/
theorem compositum (x : J → Parameter) :
    fixedField (P.joint x).ker = ⨆ j, fixedField (P.ρ j (x j)).ker := by
  have he (j) : (fixedField (P.ρ j (x j)).ker).fixingSubgroup = (P.ρ j (x j)).ker :=
    InfiniteGalois.fixingSubgroup_fixedField (k := ℚ) (K := Closure)
      ⟨_, (P.ρ j (x j)).ker.isClosed_of_isOpen (P.opened j (x j))⟩
  have hk : (⨆ j, fixedField (P.ρ j (x j)).ker).fixingSubgroup = (P.joint x).ker := by
    rw [fixing_family, P.joint_kernel]
    simp_rw [he]
  rw [← hk, InfiniteGalois.fixedField_fixingSubgroup]

variable [Fintype J]

theorem joint_open (x : J → Parameter) : IsOpen ((P.joint x).ker : Set Absolute) := by
  have he : ((P.joint x).ker : Set Absolute) = ⋂ j, ((P.ρ j (x j)).ker : Set Absolute) := by
    ext γ
    rw [Set.mem_iInter, SetLike.mem_coe, P.joint_kernel, Subgroup.mem_iInf]
    exact Iff.rfl
  rw [he]
  exact isOpen_iInter_of_finite fun j ↦ P.opened j (x j)

def threshold : ℕ := (primitive_inputs P.M P.a P.b P.ha P.localOK).choose

def cap : ℕ := Nat.card (Subgroup (∀ j, G j)) +
  (∑ j, (Nat.card (MulAut (G j)) + (P.deck j).H)) + 1

variable [∀ j, Finite (G j)]

omit [∀ j, Finite (G j)] in
theorem cap_aux (i : J) : Nat.card (MulAut (G i)) + (P.deck i).H ≤ P.cap := by
  have hs := single_le_sum (f := fun j ↦ Nat.card (MulAut (G j)) + (P.deck j).H)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  unfold cap
  omega

/-- The uniform fibre data are constructed from the Galois correspondence
and the descent equations for the individual factors. -/
def fibres : TwistFibres J (fun _ ↦ Parameter) (fun _ ↦ Inside) Inside where
  subfields _ := subfields (∀ j, G j)
  twists j := (P.deck j).twists
  L := P.cap
  Lpos := Nat.succ_pos _
  sub_bound _ E := (subfields_card (∀ j, G j) E).trans (by unfold cap; omega)
  twist_bound j K := (P.deck j).twists_card K |>.trans (by have := P.cap_aux j; omega)
  point_bound j K _ ht := ((P.deck j).twists_points K ht).trans (by have := P.cap_aux j; omega)

theorem match_twist (x : J → Parameter) (hx : ∀ j, ∃ l, x j ∈ P.samples j l)
    (hs : Surjective (P.joint x)) (j : J) :
    ∃ K ∈ P.fibres.subfields j (fixedField (P.joint x).ker),
      ∃ s ∈ P.fibres.twists j K, x j ∈ s := by
  obtain ⟨l, hl⟩ := hx j
  have he := (field_of_quotient _ (P.joint_open x) hs).2
  refine ⟨fixedField (P.ρ j (x j)).ker, mem_subfields _ he ?_, ?_⟩
  · rw [P.compositum]
    exact le_iSup (fun i : J ↦ fixedField (P.ρ i (x i)).ker) j
  · exact (P.deck j).parameters_cover _ _ (P.opened j _) (P.factor_onto x hs j)
      (P.fibre _ l _ hl)

end Pencils

end BeyondBox.FieldProducts
