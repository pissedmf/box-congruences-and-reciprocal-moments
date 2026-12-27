module

public import BeyondBox.QuotientLift.Coordinates
public import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# Automorphisms of powers of the simple group
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

/-- A multiplicative property of a finite direct power follows by checking each
coordinate separately. No commutativity of the factors is needed. -/
lemma by_coordinates {I S : Type*} [Finite I] [DecidableEq I] [Group S]
    {P : (I → S) → Prop} (hone : P 1) (hmul : ∀ a b, P a → P b → P (a*b))
    (hs : ∀ i x, P (Pi.mulSingle i x)) (f : I → S) : P f := by
  let _ := Fintype.ofFinite I
  have aux (T : Finset I) : P (fun i ↦ if i ∈ T then f i else 1) := by
    induction T using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, ite_false]; exact hone
    | @insert i T hi ih =>
      have e : (fun j ↦ if j ∈ insert i T then f j else 1) =
          Pi.mulSingle i (f i) * (fun j ↦ if j ∈ T then f j else 1) := by
        funext j
        by_cases h : j = i
        · subst j
          simp [hi]
        · simp [h]
      rw [e]
      exact hmul _ _ (hs i (f i)) ih
  simpa using aux Finset.univ

/-- A simple nonabelian quotient of a finite direct power of itself uses one factor.
Finiteness of the simple group is used to upgrade an injective endomorphism. -/
theorem single_projection {I S : Type*} [Finite I] [Group S] [Finite S] [IsSimpleGroup S]
    (hc : Subgroup.center S = ⊥) (f : (I → S) →* S) (hf : Surjective f) :
    ∃ i : I, ∃ φ : MulAut S, ∀ x, f x = φ (x i) := by
  have hex : ∃ i x, f (Pi.mulSingle i x) ≠ 1 := by
    by_contra! he
    obtain ⟨z, hz⟩ := exists_ne (1 : S)
    obtain ⟨x, rfl⟩ := hf z
    exact hz (by_coordinates (P := fun a ↦ f a = 1) (map_one f)
      (fun a b ha hb ↦ by rw [map_mul, ha, hb, mul_one]) he x)
  obtain ⟨i,x,hx⟩ := hex
  let θ : S →* S := f.comp (MonoidHom.mulSingle (fun _ : I ↦ S) i)
  have ht : θ.ker ≠ ⊤ := fun h ↦ hx
    (show x ∈ θ.ker by rw [h]; exact Subgroup.mem_top x)
  have hi : Injective θ := (MonoidHom.ker_eq_bot_iff θ).mp
    ((Subgroup.Normal.eq_bot_or_eq_top θ.ker).resolve_right ht)
  let φ : MulAut S := MulEquiv.ofBijective θ ⟨hi, Finite.surjective_of_injective hi⟩
  refine ⟨i, φ, fun a ↦ by_coordinates (P := fun b ↦ f b = φ (b i))
    (by rw [map_one, Pi.one_apply, map_one])
    (fun _ _ h k ↦ by rw [map_mul, Pi.mul_apply, map_mul, h, k]) ?_ a⟩
  intro j y
  by_cases h : i = j
  · subst j
    rw [Pi.mulSingle_eq_same]
    rfl
  rw [Pi.mulSingle_eq_of_ne h, map_one]
  apply Subgroup.mem_bot.mp
  rw [← hc]
  apply Subgroup.mem_center_iff.mpr
  intro z
  obtain ⟨w, rfl⟩ := φ.surjective z
  exact (Pi.mulSingle_commute (f := fun _ : I ↦ S) h w y).map f

namespace Factors

variable {I : Type*} [Finite I]

/-- The incoming simple factor and its change of labels. -/
structure Source (F : MulAut (I → A5)) (i : I) where
  coord : I
  iso : MulAut A5
  eq : ∀ x, F x i = iso (x coord)

def source (F : MulAut (I → A5)) (i : I) : Source F i := by
  letI : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  let f : (I → A5) →* A5 := MonoidHom.mk' (fun x ↦ F x i) fun a b ↦ by
    rw [map_mul, Pi.mul_apply]
  have hf : Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := F.surjective (fun _ ↦ y)
    exact ⟨x, show F x i = y by rw [hx]⟩
  have he := single_projection (alternatingGroup.center_eq_bot (by simp)) f hf
  exact ⟨he.choose, he.choose_spec.choose, he.choose_spec.choose_spec⟩

omit [Finite I] in
lemma Source.unique {F : MulAut (I → A5)} {i : I} (a b : Source F i) :
    a.coord = b.coord ∧ a.iso = b.iso := by
  have hi : a.coord = b.coord := by
    by_contra h
    obtain ⟨x,hx⟩ := exists_ne (1 : A5)
    have e := (a.eq (Pi.mulSingle a.coord x)).symm.trans (b.eq _)
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (Ne.symm h), map_one] at e
    exact hx (a.iso.injective (e.trans (map_one _).symm))
  exact ⟨hi, DFunLike.ext _ _ (fun x ↦ (a.eq (fun _ ↦ x)).symm.trans (b.eq _))⟩

lemma source_mul (F H : MulAut (I → A5)) (i : I) :
    (source (F * H) i).coord = (source H (source F i).coord).coord ∧
    (source (F * H) i).iso = (source F i).iso * (source H (source F i).coord).iso := by
  refine (source (F * H) i).unique ⟨_, _, fun x ↦ ?_⟩
  change F (H x) i = (source F i).iso ((source H (source F i).coord).iso _)
  rw [(source F i).eq, (source H _).eq]

lemma source_inner (x : I → A5) (i : I) :
    (source (MulAut.conj x) i).coord = i ∧
    (source (MulAut.conj x) i).iso = MulAut.conj (x i) :=
  (source (MulAut.conj x) i).unique ⟨i, MulAut.conj (x i), fun _ ↦ rfl⟩

lemma source_one (i : I) : (source (1 : MulAut (I → A5)) i).coord = i :=
  ((source 1 i).unique ⟨i, 1, fun _ ↦ rfl⟩).1

lemma inverse_source (F : MulAut (I → A5)) (i : I) :
    (source F (source F⁻¹ i).coord).coord = i := by
  rw [← (source_mul _ _ _).1, inv_mul_cancel, source_one]

/-- The action of all automorphisms on the simple factors. -/
def move : MulAut (I → A5) →* Perm I := MonoidHom.mk'
  (fun F ↦ ⟨fun i ↦ (source F⁻¹ i).coord, fun i ↦ (source F i).coord, inverse_source F,
    fun i ↦ by
      change (source F⁻¹ (source F i).coord).coord = i
      rw [← (source_mul _ _ _).1, mul_inv_cancel, source_one]⟩) fun F H ↦ by
  ext i
  change (source (F * H)⁻¹ i).coord = (source F⁻¹ (source H⁻¹ i).coord).coord
  rw [mul_inv_rev, (source_mul _ _ _).1]

lemma move_inner (x : I → A5) : move (MulAut.conj x) = 1 := by
  ext i
  change (source (MulAut.conj x)⁻¹ i).coord = i
  rw [← map_inv, (source_inner _ _).1]

def component (F : MulAut (I → A5)) (i : I) := (source F (move F i)).iso

lemma component_mul (F H : MulAut (I → A5)) (i : I) :
    component (F * H) i = component F (move H i) * component H i := by
  rw [component, component, component, map_mul, Perm.mul_apply, (source_mul _ _ _).2]
  rw [show (source F (move F (move H i))).coord = move H i from inverse_source _ _]

lemma component_inner (x : I → A5) (i : I) : component (MulAut.conj x) i = MulAut.conj (x i) := by
  rw [component, move_inner, Perm.one_apply, (source_inner _ _).2]

end Factors
end BeyondBox.QuotientLift
