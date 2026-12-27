module

public import BeyondBox.GranvilleTwists.Saving
public import BeyondBox.GranvilleTwists.Orbit
public import Mathlib.Data.Set.Card

/-!
# Transfer an argument estimate to the distinct signed twists
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.GranvilleTwists

variable {A G : Type*} {D : A → ℤ} [Fintype G] [Nonempty G]
  {j n : ℕ} {c : ℝ}

/-- The count with a restriction `R` on the signed kernel, including
the cases needed for ordering by discriminant. -/
def count (Sol R : ℤ → Prop) (X : ℝ) : ℝ :=
  (({d : ℤ | Sol d ∧ R d ∧ (d.natAbs : ℝ) ≤ X} : Set ℤ).ncard : ℝ)

/-- A window in the full set of arguments. -/
def small (H : A → ℝ) (m : A → ℕ) (T : ℝ) (x : A) : Prop :=
  H x ≤ T ^ (1 + 1 / 400 : ℝ) ∧ (m x : ℝ) ≤ T ^ (1 / 100 : ℝ)

theorem count_eq_image (Sol R : ℤ → Prop) (X : ℝ) (s : Finset A) (aff : A → Prop)
    (hSol : ∀ d, Sol d ↔ ∃ x, aff x ∧ D x = d)
    (hs : ∀ x, x ∈ s ↔ R (D x) ∧ ((D x).natAbs : ℝ) ≤ X) :
    count Sol R X = ((s.filter aff).image D).card := by
  have heq : {d : ℤ | Sol d ∧ R d ∧ (d.natAbs : ℝ) ≤ X} =
      ↑((s.filter aff).image D) := by
    ext d
    constructor
    · rintro ⟨h, hr, hX⟩
      obtain ⟨x, hx, rfl⟩ := (hSol d).mp h
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨(hs x).mpr ⟨hr, hX⟩, hx⟩, rfl⟩
    · intro hd
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
      obtain ⟨h, ha⟩ := mem_filter.mp hx
      exact ⟨(hSol _).mpr ⟨x, ha, rfl⟩, (hs x).mp h⟩
  rw [count, heq, Set.ncard_coe_finset]

/-- Both errors refer to the window. No symmetry preserves it by
assumption. The comparison uses the group on the uncut set. -/
theorem Symmetries.distinct (M : Symmetries A G D) (hj : 0 < j)
    (S W : ℝ → Finset A) (aff : A → Prop) (B : Finset A)
    (haff : ∀ x, ¬ aff x → x ∈ B)
    (hS : ∀ᶠ T : ℝ in atTop, ∀ g x, x ∈ S T → M.move g x ∈ S T)
    (hW : ∀ T, W T ⊆ S T)
    (hdiscard : Saved j (fun T ↦ ((S T \ W T).card : ℝ)))
    (hpairs : Saved j (fun T ↦ ((M.pairs (W T)).card : ℝ)))
    (hcount : PowerSaving j (fun T ↦ ((S T).card : ℝ)) c) :
    PowerSaving j (fun T ↦ (((S T).filter aff).image D).card)
      (c / Fintype.card G) := by
  obtain ⟨E, hE⟩ := M.regular
  have hG : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  refine divide_main_term hG (Close.transfer ?_ hcount)
  have hrest := ((Saved.constant hj
    ((Fintype.card G : ℝ) * E.card + (Fintype.card G : ℝ) * B.card)).add hpairs).add hdiscard
  change Saved j (fun t ↦ |(Fintype.card G : ℝ) * (((S t).filter aff).image D).card - (S t).card|)
  apply hrest.mono
  filter_upwards [hS] with T ht
  have hB : S T ⊆ (S T).filter aff ∪ B := by
    intro x hx
    by_cases ha : aff x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, ha⟩)
    · exact mem_union_right _ (haff x ha)
  obtain ⟨h₁, h₂⟩ := M.compare (S T) (W T) ((S T).filter aff) E B hE ht (hW T)
    (filter_subset _ _) hB
  have H₁ : (Fintype.card G : ℝ) * (((S T).filter aff).image D).card ≤
      (S T).card + (Fintype.card G : ℝ) * E.card := by exact_mod_cast h₁
  have H₂ : ((S T).card : ℝ) ≤
      (Fintype.card G : ℝ) * (((S T).filter aff).image D).card +
      (Fintype.card G : ℝ) * B.card + (M.pairs (W T)).card + (S T \ W T).card := by
    exact_mod_cast h₂
  have h₃ : 0 ≤ (Fintype.card G : ℝ) * B.card := by positivity
  have h₄ : 0 ≤ (Fintype.card G : ℝ) * E.card := by positivity
  have h₅ : 0 ≤ ((M.pairs (W T)).card : ℝ) := by positivity
  have h₆ : 0 ≤ ((S T \ W T).card : ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Transfer to a count of solvable signed twists in the original
parameter, allowing a fixed finite set to be deleted at infinity. -/
theorem Symmetries.asymptotic (M : Symmetries A G D) (hj : 0 < j) (hn : 0 < n)
    (S W : ℝ → Finset A) (Sol R : ℤ → Prop) (aff : A → Prop) (B : Finset A)
    (haff : ∀ x, ¬ aff x → x ∈ B)
    (hSol : ∀ d, Sol d ↔ ∃ x, aff x ∧ D x = d)
    (hS : ∀ᶠ T : ℝ in atTop, ∀ x, x ∈ S T ↔
      R (D x) ∧ ((D x).natAbs : ℝ) ≤ T^n)
    (hW : ∀ T, W T ⊆ S T)
    (hdiscard : Saved j (fun T ↦ ((S T \ W T).card : ℝ)))
    (hpairs : Saved j (fun T ↦ ((M.pairs (W T)).card : ℝ)))
    (hcount : PowerSaving j (fun T ↦ ((S T).card : ℝ)) c) :
    MainTerm (count Sol R) (c / Fintype.card G) ((j:ℝ) / n) := by
  have hinv : ∀ᶠ T : ℝ in atTop, ∀ g x, x ∈ S T → M.move g x ∈ S T := by
    filter_upwards [hS] with T ht
    intro g x hx
    rw [ht, M.preserve]
    exact (ht x).mp hx
  obtain ⟨κ, C, hκ, hC, h⟩ := M.distinct hj S W aff B haff hinv hW hdiscard hpairs hcount
  refine to_main_term hn ⟨κ, C, hκ, hC, ?_⟩
  filter_upwards [hS, h] with T hs ht
  rwa [count_eq_image Sol R _ (S T) aff hSol hs]

end BeyondBox.GranvilleTwists
