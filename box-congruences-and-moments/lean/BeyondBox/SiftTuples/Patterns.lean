module

public import BeyondBox.SiftTuples.Lists

/-!
# Rare-pattern probabilities from independent empty-band moments
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

variable {X J : Type*} [Fintype X]

/-- Mass of an event under a finite weight. -/
def event (w : X → ℝ) (f : X → Prop) : ℝ := ∑ x, if f x then w x else 0

theorem event_congr (w : X → ℝ) {f g : X → Prop} (h : ∀ x, f x ↔ g x) :
    event w f = event w g := by
  rw [show f = g from funext fun x => propext (h x)]

def occupied (B : Finset J) (empty : J → X → Prop) (x : X) :=
  B.filter fun j => ¬empty j x

/-- Only joint emptiness probabilities are needed to recover every pattern. -/
def emptyMoments (w : X → ℝ) (empty : J → X → Prop) (δ : J → ℝ) : Prop :=
  ∀ F : Finset J, event w (fun x => ∀ j ∈ F, empty j x) = ∏ j ∈ F, δ j

theorem mixed_moments {w : X → ℝ} {empty : J → X → Prop} {δ : J → ℝ}
    (h : emptyMoments w empty δ) (A B : Finset J) (hd : Disjoint A B) :
    event w (fun x => (∀ j ∈ A, empty j x) ∧ ∀ j ∈ B, ¬empty j x) =
      (∏ j ∈ A, δ j) * ∏ j ∈ B, (1 - δ j) := by
  induction B using Finset.induction_on generalizing A with
  | empty =>
    simp only [notMem_empty, IsEmpty.forall_iff, implies_true, and_true, prod_empty, mul_one]
    exact h A
  | @insert b B hb ih =>
    have ha : b ∉ A := fun h => disjoint_left.mp hd h (mem_insert_self _ _)
    have h₀ : Disjoint A B := Disjoint.mono_right (subset_insert b B) hd
    have h₁ : Disjoint (insert b A) B := disjoint_insert_left.mpr ⟨hb, h₀⟩
    have hm : event w (fun x => (∀ j ∈ A, empty j x) ∧ ∀ j ∈ insert b B, ¬empty j x)
        + event w (fun x => (∀ j ∈ insert b A, empty j x) ∧ ∀ j ∈ B, ¬empty j x) =
        event w (fun x => (∀ j ∈ A, empty j x) ∧ ∀ j ∈ B, ¬empty j x) := by
      unfold event
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      by_cases hbx : empty b x <;> simp [hbx]
    rw [ih _ h₁, ih _ h₀, prod_insert ha] at hm
    rw [prod_insert hb]
    linarith

theorem exact_pattern {w : X → ℝ} {empty : J → X → Prop} {δ : J → ℝ}
    (h : emptyMoments w empty δ) {A B : Finset J} (ha : A ⊆ B) :
    event w (fun x => occupied B empty x = A) =
      ∏ j ∈ B, (if j ∈ A then 1 - δ j else δ j) := by
  have he (x : X) : occupied B empty x = A ↔
      (∀ j ∈ B \ A, empty j x) ∧ ∀ j ∈ A, ¬empty j x := by
    constructor
    · intro hx
      refine ⟨fun j hj => Classical.byContradiction fun hn => ?_, fun j hj => ?_⟩
      · exact (mem_sdiff.mp hj).2 (hx ▸ (mem_filter.mpr ⟨(mem_sdiff.mp hj).1, hn⟩ :
          j ∈ occupied B empty x))
      · exact (mem_filter.mp (show j ∈ occupied B empty x from hx.symm ▸ hj)).2
    · rintro ⟨h₀, h₁⟩
      ext j
      rw [occupied, mem_filter]
      constructor
      · exact fun hj => Classical.byContradiction fun hj' => hj.2 (h₀ j (mem_sdiff.mpr ⟨hj.1, hj'⟩))
      · exact fun hj => ⟨ha hj, h₁ j hj⟩
  rw [event_congr w he, mixed_moments h _ _ sdiff_disjoint, ← prod_sdiff ha]
  exact congrArg₂ (· * ·)
    (prod_congr rfl fun _ hj => by rw [ite_eq_right (mem_sdiff.mp hj).2])
    (prod_congr rfl fun _ hj => by rw [ite_eq_left hj])

theorem family_probability {w : X → ℝ} {empty : J → X → Prop} {δ : J → ℝ}
    (h : emptyMoments w empty δ) (B : Finset J) (F : Finset (Finset J)) (hf : F ⊆ B.powerset) :
    event w (fun x => occupied B empty x ∈ F) =
      ∑ A ∈ F, ∏ j ∈ B, (if j ∈ A then 1 - δ j else δ j) := by
  have he : event w (fun x => occupied B empty x ∈ F) =
      ∑ A ∈ F, event w (fun x => occupied B empty x = A) := by
    unfold event
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : occupied B empty x ∈ F
    · rw [ite_eq_left hx, sum_eq_single_of_mem _ hx]
      · simp
      · exact fun A _ hA => ite_eq_right hA.symm
    · rw [ite_eq_right hx]
      exact (sum_eq_zero (fun A hA => ite_eq_right (fun h : occupied B empty x = A => hx (h.symm ▸ hA)))).symm
  rw [he]
  exact sum_congr rfl fun _ ha => exact_pattern h (mem_powerset.mp (hf ha))

end BeyondBox.SiftTuples
