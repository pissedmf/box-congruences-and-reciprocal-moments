module

public import BeyondBox.SpecializationFields.Generic
public import BeyondBox.FieldParameters.Asymptotic

/-!
# Thinness for disconnected parameters using the same fixed-cover input
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.FieldParameters
open scoped Classical

namespace BeyondBox.SpecializationFields

namespace FibreAlgebra

variable {τ ν H : Type*} [Group H] {m : ℕ}

abbrev Selection (m j : ℕ) := {s : Finset (Fin m) // s.card = j}

def selections (a : H →* Perm m) (j : ℕ) : H →* Equiv.Perm (Selection m j) where
  toFun h := (a h).finsetCongr.subtypeEquiv (fun s => by
    simp only [Equiv.finsetCongr_apply,card_map])
  map_one' := by
    apply Equiv.ext
    intro s
    apply Subtype.ext
    change (a 1).finsetCongr s.1 = s.1
    rw [map_one]
    exact congrArg (fun e : Equiv.Perm (Finset (Fin m)) => e s.1) Equiv.finsetCongr_refl
  map_mul' g h := by
    apply Equiv.ext
    intro s
    apply Subtype.ext
    change (a (g*h)).finsetCongr s.1 = (a g).finsetCongr ((a h).finsetCongr s.1)
    rw [map_mul]
    exact congrArg (fun e : Equiv.Perm (Finset (Fin m)) => e s.1)
      (Equiv.finsetCongr_trans (a h) (a g)).symm

theorem fixed_selections (a : H →* Perm m) (j : ℕ) :
    hasFixed (selections a j) ↔ liftable (equivalentAt a) j := by
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s.1,s.2,?_⟩
    rintro i hi _ ⟨h,rfl⟩
    have he : s.1.map (a h).toEmbedding = s.1 := congrArg Subtype.val (hs h)
    rw [← he]
    exact mem_map.mpr ⟨i,hi,rfl⟩
  rintro ⟨s,hj,hs⟩
  refine ⟨⟨s,hj⟩,fun h => ?_⟩
  apply Subtype.ext
  change s.map (a h).toEmbedding = s
  apply eq_of_subset_of_card_le _ (by simp)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  exact hs i hi _ ⟨h,rfl⟩

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

def subsetAction (E : Generic k L m) (U : Numbered τ m) (j : ℕ) :
    FamilyAction (L ≃ₐ[k] L) τ (Selection m j) where
  generic := selections E.action j
  fibre x := selections (U.action x) j

/-- The fibre criterion and the fixed-cover estimates follow from Galois
actions on the finite algebras and the covers of proper nonempty subsets. -/
def fibres [Normal k L] (A : Parameters τ ν) (E : Generic k L m) (U : Numbered τ m)
    (hm : 0 < m) {valid : ∀ α : Type, FamilyAction (L ≃ₐ[k] L) τ α → Prop}
    (serre : Serre A.H valid)
    (h : ∀ j ∈ Ico 1 m, valid (Selection m j) (subsetAction E U j)) :
    Fibres A m (connected ∘ U.labels) where
  generic := equivalentAt E.action
  fibre x := equivalentAt (U.action x)
  transitive := E.transitive
  orbit x := orbit_equivalence _
  criterion x := sheet_transitive (U.sheets x) hm
  serre := by
    intro j hj hn
    have hg : ¬hasFixed (subsetAction E U j).generic :=
      fun he => hn ((fixed_selections _ _).mp he)
    obtain ⟨C,hC,hc⟩ := serre _ _ (h j hj) hg
    refine ⟨C,hC,?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    apply hc _ (Real.one_le_rpow hT (by unfold δ; norm_num : 0 ≤ 1 + δ))
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    exact ⟨(A.mem_short T hT x).mp h₁,(fixed_selections _ _).mpr h₂⟩

end FibreAlgebra

end BeyondBox.SpecializationFields
