module

public import BeyondBox.TwistDirections.Census

/-!
# Boundary control through two nested pairs of logarithmic regions
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.TwistDirections

namespace Census

private theorem sum_cut {P : Type*} (s t : Finset P) (f : P → ℝ) (ht : t ⊆ s) :
    (∑ p ∈ s, if p ∈ t then f p else 0) = ∑ p ∈ t, f p := by
  have he : s.filter (fun p => p ∈ t) = t := by
    ext p
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨ht h,h⟩⟩
  rw [← sum_filter,he]

variable {n : ℕ} {P V : Type*} {T : Profiles n P} {J : Finset (Fin n)}
  {α η X C E : ℝ}

theorem boundary_bound (G : Census T V J α η X C E) (hc : 0 < C)
    (hη : 0 < η) (hη' : η < 1) (hX : 1 < X)
    (hw : heightWindow T J α η X E) (hf : beyondFace T J α η X C) :
    |G.vectorCount - G.coreCount| ≤ archCost C * Real.sqrt X * T.boundary J (4*α) η X := by
  let I := T.core J (4*α) η X
  let O := T.hood J (4*α) η X
  let B := T.baseSet (4*α) η X
  let D := T.full (4*α) η X
  let A := archCost C * Real.sqrt X
  let g := fun p => if p ∈ I then ((G.window p).card:ℝ) else 0
  let e := fun p => 3*η*T.b p + (if p ∈ D \ B then T.b p else 0) +
    (if p ∈ O \ I then T.b p else 0)
  have hA : 0 ≤ A := by unfold A archCost; positivity
  have hi : I ⊆ B := T.core_base J hX
  have hd : B ⊆ D := T.base_full hη hη' hX
  have ho : O ⊆ D := T.hood_full J hη' hX
  have he : ∀ p ∈ D, |((G.counted p).card:ℝ) - g p| ≤ A * e p := by
    intro p hp
    have hb := T.major.nonneg p
    have hu : ((G.counted p).card:ℝ) ≤ A * T.b p := G.upper hp
    by_cases h : p ∈ I
    · have hl : ((G.window p).card:ℝ) ≤ (G.counted p).card :=
        Nat.cast_le.mpr (card_le_card (G.inside hw h))
      have h0 : p ∉ D \ B := fun hp' => (mem_sdiff.mp hp').2 (hi h)
      have h1 : p ∉ O \ I := fun hp' => (mem_sdiff.mp hp').2 h
      unfold g e
      rw [ite_eq_left h, ite_eq_right h0, ite_eq_right h1, add_zero, add_zero,
        abs_of_nonneg (sub_nonneg.mpr hl)]
      exact G.window_loss hp hη hη' hc
    · unfold g e
      rw [ite_eq_right h, sub_zero, abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ (G.counted p).card)]
      have hn0 : 0 ≤ (if p ∈ D \ B then T.b p else 0) := by split <;> first | exact hb | exact le_rfl
      have hn1 : 0 ≤ (if p ∈ O \ I then T.b p else 0) := by split <;> first | exact hb | exact le_rfl
      by_cases hm : p ∈ B
      · by_cases hn : p ∈ O
        · rw [ite_eq_left (mem_sdiff.mpr ⟨hn,h⟩ : p ∈ O \ I)]
          exact hu.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
            (add_nonneg (by positivity) hn0)) hA)
        · have hf' : ((G.counted p).card:ℝ) ≤ A * (η * T.b p) :=
            G.outside hf hp hm hn hη hη' hc
          exact hf'.trans (mul_le_mul_of_nonneg_left (by
            linarith [show 0 ≤ η*T.b p by positivity]) hA)
      · rw [ite_eq_left (mem_sdiff.mpr ⟨hp,hm⟩ : p ∈ D \ B)]
        exact hu.trans (mul_le_mul_of_nonneg_left (by
          linarith [show 0 ≤ η*T.b p by positivity]) hA)
  have hg : (∑ p ∈ D, g p) = G.coreCount :=
    sum_cut D I _ (hi.trans hd)
  have hb : (∑ p ∈ D, e p) = T.boundary J (4*α) η X := by
    unfold e
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum,
      sum_cut D (D \ B) T.b sdiff_subset, sum_cut D (O \ I) T.b (sdiff_subset.trans ho)]
    rfl
  rw [← hg, ← hb, vectorCount, ← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum he)

end Census

end BeyondBox.TwistDirections
