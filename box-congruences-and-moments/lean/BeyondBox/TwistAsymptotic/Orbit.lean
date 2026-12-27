module

public import BeyondBox.TwistAsymptotic.Lines
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image

/-!
# Finite-root translates of a nonbranch direction
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistAsymptotic

def RootSet (A B : ℚ) (R : Finset ℚ) : Prop := ∀ r : ℚ, r ∈ R ↔ cubic A B r = 0

/-- Translation by each finite rational two-torsion point preserves eligibility
and has no fixed direction among the eligible nontorsion points. -/
def Eligible (A B : ℚ) (R S : Finset ℚ) : Prop :=
  ∀ x ∈ S, cubic A B x ≠ 0 ∧ ∀ r ∈ R, translateX A r x ∈ S ∧ translateX A r x ≠ x

def orbit (A : ℚ) (R : Finset ℚ) (x : ℚ) : Finset ℚ :=
  insert x (R.image fun r => translateX A r x)

/-- Two coincident translates force a fixed point for the third root. -/
theorem third_fixes {A B x r s : ℚ} (hr : cubic A B r = 0) (hs : cubic A B s = 0)
    (hx : cubic A B x ≠ 0) (hrs : r ≠ s) (he : translateX A r x = translateX A s x) :
    cubic A B (-r - s) = 0 ∧ translateX A (-r - s) x = x := by
  have hxr : x - r ≠ 0 := sub_ne_zero.mpr fun h => hx (by rw [h]; exact hr)
  have hxs : x - s ≠ 0 := sub_ne_zero.mpr fun h => hx (by rw [h]; exact hs)
  unfold cubic at hr hs
  have ha : A + r ^ 2 + r * s + s ^ 2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hrs)
    linear_combination hr - hs
  have ht : cubic A B (-r - s) = 0 := by
    unfold cubic
    linear_combination hr - (2 * r + s) * ha
  refine ⟨ht, ?_⟩
  have hxt : x - (-r - s) ≠ 0 := sub_ne_zero.mpr fun h => hx (by rw [h]; exact ht)
  unfold translateX at he ⊢
  have hcross := (div_eq_div_iff hxr hxs).mp he
  apply (div_eq_iff hxt).mpr
  apply mul_left_cancel₀ (sub_ne_zero.mpr hrs)
  linear_combination -hcross + 2 * (r - s) * ha

theorem orbit_subset {A B : ℚ} {R S : Finset ℚ} (h : Eligible A B R S)
    {x : ℚ} (hx : x ∈ S) : orbit A R x ⊆ S := by
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact hx
  · obtain ⟨r, hr, rfl⟩ := mem_image.mp hy
    exact ((h x hx).2 r hr).1

theorem orbit_card {A B : ℚ} {R S : Finset ℚ} (hR : RootSet A B R)
    (h : Eligible A B R S) {x : ℚ} (hx : x ∈ S) :
    (orbit A R x).card = R.card + 1 := by
  have hi : Set.InjOn (fun r => translateX A r x) (R : Set ℚ) := by
    intro r hr s hs he
    by_contra hrs
    obtain ⟨ht, hf⟩ := third_fixes ((hR _).mp hr) ((hR _).mp hs) (h x hx).1 hrs he
    exact ((h x hx).2 _ ((hR _).mpr ht)).2 hf
  have hn : x ∉ R.image (fun r => translateX A r x) := by
    intro hmem
    obtain ⟨r, hr, he⟩ := mem_image.mp hmem
    exact ((h x hx).2 r hr).2 he
  rw [orbit, card_insert_of_notMem hn, card_image_of_injOn hi]

theorem line_mem_orbit {A B u x y : ℚ} {R : Finset ℚ} (hs : SimpleRoots A B)
    (hR : RootSet A B R) (hu : u ≠ 0) (hx : cubic A B x ≠ 0) (h : OnLine A B u x y) :
    y ∈ orbit A R x := by
  rcases line_rigid hs hu hx h with rfl | ⟨r, hr, rfl⟩
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_image.mpr ⟨r, (hR _).mpr hr, rfl⟩)

end BeyondBox.TwistAsymptotic
