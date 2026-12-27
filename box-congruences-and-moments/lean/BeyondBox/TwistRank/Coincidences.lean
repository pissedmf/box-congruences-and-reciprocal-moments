module

public import BeyondBox.TwistRank.Curves

/-!
# Coincidence estimates from the empty-boundary height inequality
-/

@[expose] public section

noncomputable section

open Filter Asymptotics Finset
open scoped Classical

namespace BeyondBox.TwistRank

/-- Geometric inputs on the resolved coincidence surface, pulled back
along a choice of lift. Exceptional sets are tracked explicitly so that
the curve calculation applies only on a proper closed locus. -/
structure Surface (Y : Type*) (locus good : Y → Prop) (H : Y → ℝ) where
  canonical : Y → ℝ
  ample : Y → ℝ
  exceptional : Set Y → Prop
  northcott : ∀ B : ℝ, ∃ S : Finset Y, ∀ y, locus y → ample y ≤ B → y ∈ S
  big : ∃ n : ℕ, 0 < n ∧ ∃ Z : Set Y, exceptional Z ∧
    ∃ C : ℝ, ∀ y, locus y → y ∉ Z → ample y ≤ n * canonical y + C
  normalize : ∀ Z W : Set Y, exceptional Z → exceptional W →
    CurveData Y (fun y => locus y ∧ y ∈ Z ∪ W) good H

namespace Surface

variable {Y : Type*} {locus good : Y → Prop} {H : Y → ℝ}
  (U : Surface Y locus good H)

def Vojta : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ Z : Set Y, U.exceptional Z ∧
    ∃ C : ℝ, ∀ y, locus y → y ∉ Z → U.canonical y ≤ ε * U.ample y + C

theorem sparse (hV : U.Vojta) : Sparse fun P S =>
    ∀ y, H y ≤ P → locus y → ¬good y → y ∈ S := by
  obtain ⟨n, hn, Z, hZ, A, hA⟩ := U.big
  obtain ⟨W, hW, C, hC⟩ := hV (1/(2*n)) (by positivity)
  obtain ⟨B, hB⟩ := U.northcott (2 * (n*C + A))
  let D := U.normalize Z W hZ hW
  refine ⟨fun P => B ∪ (D.fixed P ∪ D.rational P), ?_, ?_⟩
  · intro P y hp hy hg
    by_cases he : y ∈ Z ∪ W
    · exact mem_union_right _ (D.contains y ⟨hy,he⟩ hg _ hp)
    apply mem_union_left
    apply hB _ hy
    have h₁ := hA y hy (fun h => he (Or.inl h))
    have h₂ := hC y hy (fun h => he (Or.inr h))
    push_cast at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) n)
    have heq : (n : ℝ) * (1 / (2*n) * U.ample y + C) = U.ample y / 2 + n*C := by
      field_simp
    rw [heq] at h₃
    linarith
  · have h₀ : (fun _ : ℝ => (#B : ℝ)) =O[atTop] fun P => P := by
      simpa only [Real.rpow_one] using (saved_const (b := 1) (by norm_num) (#B : ℝ)).bound
    refine IsBigO.trans (IsBigO.of_norm_le ?_) (h₀.add (D.polylog.add D.linear))
    intro P
    rw [Real.norm_eq_abs, abs_of_nonneg (count_nonneg _ _)]
    unfold count
    rw [← Nat.cast_add, ← Nat.cast_add]
    exact Nat.cast_le.mpr ((card_union_le _ _).trans (Nat.add_le_add le_rfl (card_union_le _ _)))

end Surface

variable {A D : Type*} (C C' : Chart A D)

def comparison (C C' : Chart A D) (equiv : A × A → Prop) :=
  Surface (A × A) (fun z => C.twist z.1 = C'.twist z.2) equiv
    (fun z => max (C.height z.1) (C'.height z.2))

theorem self_collisions (U : comparison C C (fun z => z.2 ∈ C.orbit z.1)) (hV : U.Vojta) :
    Sparse C.Includes := by
  obtain ⟨B, hB, h⟩ := U.sparse hV
  exact ⟨B, fun P x y hx hy he hg => hB P (x,y) (max_le hx hy) he hg, h⟩

theorem cross_collisions (U : comparison C C' (fun _ => False)) (hV : U.Vojta) :
    Sparse (C.IncludesCross C') := by
  obtain ⟨B, hB, h⟩ := U.sparse hV
  exact ⟨B, fun P x y hx hy he => hB P (x,y) (max_le hx hy) he id, h⟩

end BeyondBox.TwistRank
