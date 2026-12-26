module

public import BeyondBox.BaseCase.Uniform

/-!
# A growing sequence from failure of a uniform constant
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments BeyondBox.Sparse BeyondBox.Height
open scoped Classical

namespace BeyondBox.BaseCase

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (W j)]
  {Λ : Finset (J → ℕ)} {θ : J → ℝ} {F : Family W} {K N d r : ℕ} {α δ σ C : ℝ}
  {p : ℕ} [Fact p.Prime]

namespace Layout

variable (L : Layout ι W Λ)

open Asymptotic Geometry Support

variable {X : Inputs D W} {pairs : Datum → Prop} {E : Sites (Σ j, D j)}

omit [∀ j, Fintype (W j)] in
theorem sequence (ha : 0 < α) (h : ¬Uniform D F θ K α) :
    ∃ (X : Inputs D W) (E : Sites (Σ j, D j)), Nonempty (Accepted F K X E) ∧
      X.Controlled θ ∧ Many X.S α E := by
  let T (i : ℕ) := Classical.choice (fail h i)
  let S : Scale := ⟨fun i => (T i).p,fun i => (T i).prime.out.two_le,fun i => (T i).growth ha⟩
  let X : Inputs D W := {
    S := S
    prime := fun i => (T i).prime
    g := fun i => (T i).g
    size := fun i => (T i).hw
    a := fun i => (T i).a
    start := fun i => (T i).b }
  let E := fun i => (T i).E.image (unflatten D).symm
  refine ⟨X,E,⟨⟨fun i => (T i).R,fun i => (T i).member,?_,?_⟩⟩,
    fun i => (T i).small,?_⟩
  · intro i x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [Equiv.apply_symm_apply]
    exact (T i).contained hy
  · intro i x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [Equiv.apply_symm_apply]
    exact (T i).accepted _ hy
  intro c
  filter_upwards [(eventually_ge_atTop c).filter_mono Nat.hyperfilter_le_atTop] with i hi
  rw [show (E i).card = (T i).E.card from card_image_of_injective _ (unflatten D).symm.injective]
  apply lt_of_le_of_lt _ (T i).many
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hi).trans
    (le_add_of_nonneg_right (by positivity))) (by positivity)

theorem uniform (h : L.Presents F) (hv : Truncated pairs)
    {ρ : ℚ} (P : Contact.Parameters L.Γ L.b θ K N ρ δ)
    (ha : 0 < α) (hn : 0 < Fintype.card (Σ j, D j))
    (hs : Height.weight ι δ < separation D α)
    (hm : L.Models pairs D θ K N δ (separation D α)) : Uniform D F θ K α := by
  by_contra h'
  obtain ⟨X,E,⟨H⟩,hd,he⟩ := sequence ha h'
  exact L.exclude h hv H hd P ha hn hs hm he

end Layout

end BeyondBox.BaseCase
