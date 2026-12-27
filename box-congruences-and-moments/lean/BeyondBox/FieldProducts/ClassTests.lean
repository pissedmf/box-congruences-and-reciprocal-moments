module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Forcing the full group by local conjugacy tests
-/

@[expose] public section

noncomputable section

open Function
open scoped Classical

namespace BeyondBox.FieldProducts

variable {G : Type*} [Group G]

/-- The class test for a finite group. Conjugation by representatives of the
left cosets gives a map of equicardinal finite sets. All cosets paired with
the identity have the same image, so surjectivity leaves just one coset. -/
theorem full_of_conjugates [Finite G] (H : Subgroup G)
    (tests : ∀ g : G, ∃ t : G, t⁻¹ * g * t ∈ H) : H = ⊤ := by
  let d : (G ⧸ H) × H → G := fun x ↦ x.1.out * (x.2 : G) * x.1.out⁻¹
  have hs : Surjective d := by
    intro g
    obtain ⟨t, ht⟩ := tests g
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul H t
    refine ⟨(t, u⁻¹ * ⟨_, ht⟩ * u), ?_⟩
    simp only [d, hu, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  have hi : Injective d :=
    (Finite.injective_iff_surjective_of_equiv Subgroup.groupEquivQuotientProdSubgroup.symm).mpr hs
  apply top_unique
  intro g _
  have h : (((1 : G) : G ⧸ H), (1 : H)) = ((g : G ⧸ H), (1 : H)) := by
    apply hi
    simp [d]
  have h' := QuotientGroup.eq.mp (congrArg Prod.fst h)
  simpa using h'

/-- A homomorphism is onto as soon as the imposed local Frobenius tests
give every conjugacy class. -/
theorem surj_of_tests [Finite G] {Γ : Type*} [Group Γ] (ρ : Γ →* G)
    (tests : ∀ g : G, ∃ (t : G) (γ : Γ), ρ γ = t⁻¹ * g * t) : Surjective ρ := by
  apply MonoidHom.range_eq_top.mp
  exact full_of_conjugates ρ.range tests

variable {Ω S : Type*} [Fintype Ω] [DecidableEq Ω] [Group S]

/-- A subgroup containing each separately supported factor is the entire
finite direct product. No commutativity within a factor is needed. -/
theorem full_of_coordinates (H : Subgroup (Ω → S))
    (coords : ∀ i (s : S), Pi.mulSingle i s ∈ H) : H = ⊤ := by
  apply top_unique
  intro a _
  have aux (u : Finset Ω) : ∃ x ∈ H, ∀ i ∈ u, x i = a i := by
    induction u using Finset.induction_on with
    | empty => exact ⟨1, H.one_mem, by simp⟩
    | @insert i u hi ih =>
      obtain ⟨x, hx, hx'⟩ := ih
      refine ⟨x * Pi.mulSingle i ((x i)⁻¹ * a i), H.mul_mem hx (coords i _), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with h | h
      · subst j
        simp
      · have hji : j ≠ i := fun e ↦ hi (e ▸ h)
        simp [Pi.mulSingle_eq_of_ne hji, hx' j h]
  obtain ⟨x, hx, hx'⟩ := aux Finset.univ
  rwa [← show x = a from funext fun i ↦ hx' i (Finset.mem_univ _)]

/-- Aligned class tests in the kernel force the full image in an extension
of a quotient by a direct power. This applies equally to multiple orbits
and to a nonfaithful action on the factors. -/
theorem full_extension_of_tests [Finite S] {J : Type*} [Group J]
    (π : G →* J) (ι : (Ω → S) →* G) (ker : π.ker ≤ ι.range)
    (H : Subgroup G) (quot : ∀ j : J, ∃ x ∈ H, π x = j)
    (tests : ∀ i : Ω, ∀ s : S, ∃ t : S, ι (Pi.mulSingle i (t⁻¹ * s * t)) ∈ H) :
    H = ⊤ := by
  have complete : H.comap ι = ⊤ := by
    refine full_of_coordinates _ fun i s ↦ ?_
    have h : (H.comap ι).comap (MonoidHom.mulSingle (fun _ : Ω ↦ S) i) = ⊤ :=
      full_of_conjugates _ (tests i)
    exact show s ∈ (H.comap ι).comap (MonoidHom.mulSingle (fun _ : Ω ↦ S) i) by
      rw [h]
      exact Subgroup.mem_top _
  apply top_unique
  intro x _
  obtain ⟨y, hy, hxy⟩ := quot (π x)
  have hk : x * y⁻¹ ∈ π.ker := by simp [MonoidHom.mem_ker, hxy]
  obtain ⟨u, hu⟩ := ker hk
  have hu' : u ∈ H.comap ι := by rw [complete]; exact Subgroup.mem_top _
  have hm := H.mul_mem (show ι u ∈ H from hu') hy
  rwa [hu, inv_mul_cancel_right] at hm

end BeyondBox.FieldProducts
