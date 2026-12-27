module

public import BeyondBox.FieldProducts.ClassTests
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Independent simple quotients over every abelian base change
-/

@[expose] public section

noncomputable section

open Function Finset
open scoped Classical

namespace BeyondBox.FieldProducts

variable {Γ S B I : Type*} [Group Γ] [Group S] [IsSimpleGroup S] [CommGroup B]

/-- A map onto a simple group takes every other simple kernel onto the
whole group, unless the two kernels coincide. -/
theorem map_other_kernel (f g : Γ →* S) (hf : Surjective f) (hg : Surjective g)
    (hne : f.ker ≠ g.ker) : g.ker.map f = ⊤ := by
  have : (g.ker.map f).Normal := Subgroup.Normal.map inferInstance f hf
  have : (f.ker.map g).Normal := Subgroup.Normal.map inferInstance g hg
  rcases Subgroup.Normal.eq_bot_or_eq_top (g.ker.map f) with h | h
  · have hgf : g.ker ≤ f.ker := (Subgroup.map_eq_bot_iff _).mp h
    rcases Subgroup.Normal.eq_bot_or_eq_top (f.ker.map g) with h' | h'
    · exact (hne (le_antisymm ((Subgroup.map_eq_bot_iff _).mp h') hgf)).elim
    · have hk : f.ker = ⊤ := by
        rw [← Subgroup.comap_map_eq_self hgf, h', Subgroup.comap_top]
      obtain ⟨s, hs⟩ := exists_ne (1 : S)
      obtain ⟨x, rfl⟩ := hf s
      exact (hs (MonoidHom.mem_ker.mp (show x ∈ f.ker by rw [hk]; exact Subgroup.mem_top _))).elim
  · exact h

private theorem perfect_simple (hc : ¬ IsMulCommutative S) : commutator S = ⊤ :=
  (Subgroup.Normal.eq_bot_or_eq_top (commutator S)).resolve_left
    (fun h ↦ hc ((commutator_eq_bot_iff S).mp h))

/-- Intersecting two normal subgroups with full image in a perfect group
retains full image. -/
theorem map_intersection (hc : ¬ IsMulCommutative S) (f : Γ →* S)
    (P Q : Subgroup Γ) [P.Normal] [Q.Normal] (hP : P.map f = ⊤)
    (hQ : Q.map f = ⊤) : (P ⊓ Q).map f = ⊤ := by
  apply top_unique
  have h : ⁅P, Q⁆.map f = ⊤ := by
    rw [Subgroup.map_commutator, hP, hQ]
    exact perfect_simple hc
  rw [← h]
  exact Subgroup.map_mono (Subgroup.commutator_le_inf _ _)

/-- A prescribed simple quotient still has full image after restricting to
the common kernel of finitely many other quotients and an abelian map. -/
theorem independent_coordinate (hc : ¬ IsMulCommutative S)
    (ρ : I → Γ →* S) (onto : ∀ i, Surjective (ρ i))
    (distinct : ∀ i j, i ≠ j → (ρ i).ker ≠ (ρ j).ker)
    (χ : Γ →* B) (i : I) (u : Finset I) (hi : i ∉ u) :
    ∃ P : Subgroup Γ, P.Normal ∧ P ≤ χ.ker ∧
      (∀ j ∈ u, P ≤ (ρ j).ker) ∧ P.map (ρ i) = ⊤ := by
  induction u using Finset.induction_on with
  | empty =>
    refine ⟨commutator Γ, inferInstance, ?_, by simp, ?_⟩
    · rw [← Subgroup.map_eq_bot_iff, map_commutator_eq]
      apply le_bot_iff.mp
      exact (Subgroup.commutator_mono le_top le_top).trans (commutator_eq_bot B).le
    · rw [map_commutator_of_surjective (onto i), perfect_simple hc]
  | @insert j u _ ih =>
    obtain ⟨P, hP, hχ, hu, hf⟩ := ih fun h ↦ hi (mem_insert_of_mem h)
    have : P.Normal := hP
    refine ⟨P ⊓ (ρ j).ker, inferInstance, inf_le_left.trans hχ, ?_, ?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl | h
      · exact inf_le_right
      · exact inf_le_left.trans (hu k h)
    · exact map_intersection hc _ _ _ hf (map_other_kernel _ _ (onto i) (onto j)
        (distinct i j fun h ↦ hi (mem_insert.mpr (.inl h))))

/-- This is the full direct-product assertion over the abelian extension
cut out by `χ`, expressed on the absolute Galois group. -/
theorem independent_over_abelian [Fintype I] (hc : ¬ IsMulCommutative S)
    (ρ : I → Γ →* S) (onto : ∀ i, Surjective (ρ i))
    (distinct : ∀ i j, i ≠ j → (ρ i).ker ≠ (ρ j).ker)
    (χ : Γ →* B) (a : I → S) :
    ∃ γ : Γ, χ γ = 1 ∧ ∀ i, ρ i γ = a i := by
  let f : Γ →* (I → S) :=
    { toFun := fun γ i ↦ ρ i γ
      map_one' := funext fun _ ↦ map_one _
      map_mul' := fun _ _ ↦ funext fun _ ↦ map_mul _ _ _ }
  have h : χ.ker.map f = ⊤ := by
    apply full_of_coordinates
    intro i s
    obtain ⟨P, _, hχ, hρ, hf⟩ := independent_coordinate hc ρ onto distinct χ i
      (univ.erase i) (notMem_erase _ _)
    have hs : s ∈ P.map (ρ i) := hf.symm ▸ Subgroup.mem_top _
    obtain ⟨γ, hγ, hγ'⟩ := hs
    refine ⟨γ, hχ hγ, ?_⟩
    funext j
    change ρ j γ = _
    by_cases hji : j = i
    · subst j
      simpa using hγ'
    · rw [Pi.mulSingle_eq_of_ne hji]
      exact MonoidHom.mem_ker.mp (hρ j (mem_erase.mpr ⟨hji, mem_univ _⟩) hγ)
  have ha : a ∈ χ.ker.map f := by rw [h]; exact Subgroup.mem_top _
  obtain ⟨γ, hγ, hγ'⟩ := ha
  exact ⟨γ, MonoidHom.mem_ker.mp hγ, fun i ↦ congrFun hγ' i⟩

/-- In particular, any finite list of distinct icosahedral fields stays
independent over a quadratic base. -/
theorem independent_A5 [Fintype I] (ρ : I → Γ →* alternatingGroup (Fin 5))
    (onto : ∀ i, Surjective (ρ i))
    (distinct : ∀ i j, i ≠ j → (ρ i).ker ≠ (ρ j).ker)
    (χ : Γ →* B) (a : I → alternatingGroup (Fin 5)) :
    ∃ γ : Γ, χ γ = 1 ∧ ∀ i, ρ i γ = a i := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  exact independent_over_abelian (by simp [alternatingGroup.isMulCommutative_iff_card_le_three])
    ρ onto distinct χ a

section Tame

variable {T S' B' : Type*} [Group T] [Group S'] [Group B']

/-- On cyclic inertia with each projection of exponent at most two, a
nontrivial quadratic projection detects every nontrivial projection. -/
theorem cyclic_detection [IsCyclic T] (χ : T →* B') (ρ : T →* S')
    (hχ : ∀ t : T, χ t ^ 2 = 1) (hρ : ∀ t : T, ρ t ^ 2 = 1)
    (hn : ∃ t : T, χ t ≠ 1) : χ.ker ≤ ρ.ker := by
  obtain ⟨g, hg⟩ := exists_zpow_surjective T
  obtain ⟨t, ht⟩ := hn
  obtain ⟨k, rfl⟩ := hg t
  have hne : χ g ≠ 1 := by
    intro h
    simp [h] at ht
  intro x hx
  obtain ⟨m, rfl⟩ := hg x
  rw [MonoidHom.mem_ker, map_zpow] at hx ⊢
  by_cases he : ρ g = 1
  · simp [he]
  have hχ' : orderOf (χ g) = 2 := orderOf_eq_prime (hχ g) hne
  have hρ' : orderOf (ρ g) = 2 := orderOf_eq_prime (hρ g) he
  rw [← orderOf_dvd_iff_zpow_eq_one, hρ']
  rwa [← orderOf_dvd_iff_zpow_eq_one, hχ'] at hx

/-- Only the image of inertia in the pair of finite quotients must be cyclic.
The ambient group and inertia subgroup can be infinite. -/
theorem tame_pair (I : Subgroup Γ) (χ : Γ →* B') (ρ : Γ →* S')
    (cyclic : IsCyclic (I.map (χ.prod ρ)))
    (hχ : ∀ g ∈ I, χ g ^ 2 = 1) (hρ : ∀ g ∈ I, ρ g ^ 2 = 1)
    (hn : ∃ g ∈ I, χ g ≠ 1) : I ⊓ χ.ker ≤ ρ.ker := by
  let A := I.map (χ.prod ρ)
  let f := (MonoidHom.fst B' S').comp A.subtype
  let g := (MonoidHom.snd B' S').comp A.subtype
  have : IsCyclic A := cyclic
  have hf : ∀ a : A, f a ^ 2 = 1 := by
    rintro ⟨a, x, hx, rfl⟩
    exact hχ x hx
  have hg : ∀ a : A, g a ^ 2 = 1 := by
    rintro ⟨a, x, hx, rfl⟩
    exact hρ x hx
  obtain ⟨t, ht, ht'⟩ := hn
  have hker := cyclic_detection f g hf hg ⟨⟨_, t, ht, rfl⟩, ht'⟩
  intro x hx
  exact hker (show (⟨_, x, hx.1, rfl⟩ : A) ∈ f.ker from hx.2)

end Tame

end BeyondBox.FieldProducts
