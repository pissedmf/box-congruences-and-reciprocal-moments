module

public import BeyondBox.FieldProducts.ClassTests
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Permutation of symmetric factors, with arbitrary orbit structure
-/

@[expose] public section

noncomputable section

open SemidirectProduct Function Finset
open scoped Classical

namespace BeyondBox.FieldProducts

/-- The action of the quotient simply permutes the factors. -/
def permute (Ω S J : Type*) [Group S] [Group J] [MulAction J Ω] :
    J →* MulAut (Ω → S) where
  toFun q :=
    { toFun := fun f i ↦ f (q⁻¹ • i)
      invFun := fun f i ↦ f (q • i)
      left_inv := fun f ↦ funext fun i ↦ by simp
      right_inv := fun f ↦ funext fun i ↦ by simp
      map_mul' := fun _ _ ↦ rfl }
  map_one' := by
    ext f i
    change f ((1 : J)⁻¹ • i) = f i
    simp
  map_mul' := by
    intro q r
    ext f i
    change f ((q * r)⁻¹ • i) = f (r⁻¹ • q⁻¹ • i)
    rw [mul_inv_rev, mul_smul]

abbrev Permuted (Ω S J : Type*) [Group S] [Group J] [MulAction J Ω] :=
  (Ω → S) ⋊[permute Ω S J] J

variable {Ω S J : Type*} [Group S] [Group J] [MulAction J Ω]

private theorem conjugate (u : Permuted Ω S J) (a : Ω → S) :
    u * inl a * u⁻¹ = inl (u.left * permute Ω S J u.right a * u.left⁻¹) := by
  calc
    _ = (inl u.left * inr u.right : Permuted Ω S J) * inl a *
          (inl u.left * inr u.right)⁻¹ := by rw [inl_left_mul_inr_right]
    _ = _ := by
      rw [map_mul, map_mul, map_inv, inl_aut, map_inv]
      group

variable [DecidableEq Ω]

theorem permute_single (q : J) (i : Ω) (s : S) :
    permute Ω S J q (Pi.mulSingle i s) = Pi.mulSingle (q • i) s := by
  funext j
  change Pi.mulSingle (M := fun _ : Ω ↦ S) i s (q⁻¹ • j) = _
  by_cases hj : j = q • i
  · subst j
    simp
  · have h : q⁻¹ • j ≠ i := by
      intro he
      apply hj
      rw [← he, smul_inv_smul]
    rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne hj]

private theorem orbit_transfer (H : Subgroup (Permuted Ω S J))
    (q : J) (i : Ω) {u : Permuted Ω S J} (hu : u ∈ H) (hu' : u.right = q)
    (hs : ∀ s : S, inl (Pi.mulSingle i s) ∈ H) (s : S) :
    inl (Pi.mulSingle (q • i) s) ∈ H := by
  let y := u.left (q • i)
  have h := H.mul_mem (H.mul_mem hu (hs (y⁻¹ * s * y))) (H.inv_mem hu)
  rw [conjugate, hu', permute_single] at h
  have he : u.left * Pi.mulSingle (q • i) (y⁻¹ * s * y) * u.left⁻¹ =
      Pi.mulSingle (q • i) s := by
    funext j
    by_cases hj : j = q • i
    · subst j
      simp [y, ← mul_assoc]
    · simp [Pi.mulSingle_eq_of_ne hj]
  rwa [he] at h

/-- One coordinate test per conjugacy class and orbit suffices. No
hypothesis of transitivity or faithfulness on Ω is required. -/
theorem full_orbit_tests [Fintype Ω] [Finite S]
    (reps : Finset Ω) (cover : ∀ i, ∃ j ∈ reps, ∃ q : J, q • j = i)
    (H : Subgroup (Permuted Ω S J))
    (onto : ∀ q : J, ∃ u ∈ H, u.right = q)
    (tests : ∀ j ∈ reps, ∀ s : S, ∃ t : S, inl (Pi.mulSingle j (t⁻¹ * s * t)) ∈ H) :
    H = ⊤ := by
  refine full_extension_of_tests rightHom inl range_inl_eq_ker_rightHom.ge H onto ?_
  intro i s
  obtain ⟨j, hj, q, rfl⟩ := cover i
  obtain ⟨u, hu, hu'⟩ := onto q
  refine ⟨1, orbit_transfer H q j hu hu' ?_ _⟩
  have h : (H.comap inl).comap (MonoidHom.mulSingle (fun _ : Ω ↦ S) j) = ⊤ :=
    full_of_conjugates _ (tests j hj)
  intro t
  exact show t ∈ (H.comap inl).comap (MonoidHom.mulSingle (fun _ : Ω ↦ S) j) by
    rw [h]
    exact Subgroup.mem_top _

/-- The varying block action is faithful on the product of its factors. -/
def blockAction (I α : Type*) :
    (I → Equiv.Perm α) →* Equiv.Perm (I × α) where
  toFun f :=
    { toFun := fun x ↦ (x.1, f x.1 x.2)
      invFun := fun x ↦ (x.1, (f x.1).symm x.2)
      left_inv := by rintro ⟨i, a⟩; simp
      right_inv := by rintro ⟨i, a⟩; simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem blockAction_injective (I α : Type*) : Injective (blockAction I α) := by
  intro f g he
  funext i
  ext a
  exact congrArg Prod.snd (Equiv.congr_fun he (i, a))

end BeyondBox.FieldProducts
