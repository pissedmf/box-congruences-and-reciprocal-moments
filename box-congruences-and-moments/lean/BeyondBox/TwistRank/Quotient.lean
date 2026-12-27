module

public import BeyondBox.TwistRank.Orbit
public import BeyondBox.TwistRank.Union

/-!
# Passing from successful primitive vectors to distinct twists
-/

@[expose] public section

noncomputable section

open Filter Asymptotics Finset
open scoped Classical

namespace BeyondBox.TwistRank

variable {A D : Type*} {b a : ℝ}

def cutoff (b X : ℝ) := X ^ (b / 2 + b / 4)

def Sparse (H : ℝ → Finset A → Prop) : Prop :=
  ∃ B : ℝ → Finset A, (∀ P, H P (B P)) ∧ count B =O[atTop] fun P => P

theorem Sparse.saved {H : ℝ → Finset A → Prop} (h : Sparse H) (hb : 0 < b) :
    ∃ B : ℝ → Finset A, (∀ X, H (cutoff b X) (B X)) ∧ Saved b (count B) := by
  obtain ⟨B, hB, h'⟩ := h
  exact ⟨fun X => B (cutoff b X), fun X => hB _, b / 2 + b / 4, by linarith,
    h'.comp_tendsto (tendsto_rpow_atTop (show 0 < b / 2 + b / 4 by linarith))⟩

namespace Chart

variable (C C' : Chart A D)

def tail (S : ℝ → Finset A) (b : ℝ) : ℝ → ℝ :=
  count fun X => C.high (S X) (cutoff b X)

theorem leading (hb : 0 < b) (S : ℝ → Finset A)
    (stable : ∀ X, ∀ x ∈ S X, C.orbit x ⊆ S X)
    (hcoll : Sparse C.Includes) (high : Saved b (C.tail S b))
    (h : Leading b a (count S)) :
    Leading b (a / (2 * C.order)) (count fun X => C.labels (S X)) := by
  obtain ⟨B, hB, small⟩ := hcoll.saved hb
  have wpos : 0 < (2 * C.order : ℝ) := by have := C.pos; positivity
  refine h.divide wpos ?_
  let E := (2 * C.order : ℝ) * #C.exceptional
  refine ((high.add small).add (saved_const hb E)).mono ?_
  intro X
  have h₁ : 2 * (C.order : ℝ) * #(C.labels (S X)) ≤ (#(S X) : ℝ) + E := by
    unfold E
    exact_mod_cast C.lower (S X) (stable X)
  have h₂ : (#(S X) : ℝ) ≤ 2 * (C.order : ℝ) * #(C.labels (S X)) +
      C.tail S b X + count B X := by
    unfold tail count
    exact_mod_cast C.upper_cost (S X) _ _ (hB X)
  have he : 0 ≤ E := by unfold E; positivity
  have ht : 0 ≤ C.tail S b X := count_nonneg _ _
  have hs := count_nonneg B X
  change |(#(S X) : ℝ) - 2 * C.order * #(C.labels (S X))| ≤ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem overlap (hb : 0 < b) (S T : ℝ → Finset A)
    (hcoll : Sparse (C.IncludesCross C'))
    (h : Saved b (C.tail S b)) (h' : Saved b (C'.tail T b)) :
    Saved b (count fun X => C.labels (S X) ∩ C'.labels (T X)) := by
  obtain ⟨B, hB, small⟩ := hcoll.saved hb
  refine ((h.add h').add small).mono ?_
  intro X
  rw [abs_of_nonneg (count_nonneg _ _)]
  unfold tail count
  exact_mod_cast C.cross_cost C' (S X) (T X) _ _ (hB X)

end Chart
end BeyondBox.TwistRank
