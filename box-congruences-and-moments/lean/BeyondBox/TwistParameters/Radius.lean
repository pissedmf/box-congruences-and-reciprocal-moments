module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The canonical-height test for a union of whole tuples
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.TwistParameters

/-- Degrees in a family of tuples with a common largest degree. -/
structure Degrees (J I : Type*) where
  m : ℕ
  positive : 0 < m
  degree : J → I → ℕ
  upper : ∀ j i, degree j i ≤ m
  attained : ∀ j, ∃ i, degree j i = m

namespace Degrees

variable {J I : Type*} [Fintype I]
  (D : Degrees J I) {G H : J → I → ℝ} {B x t r : ℝ}

def top (j : J) := univ.filter fun i => D.degree j i = D.m

lemma top_nonempty (j : J) : (D.top j).Nonempty := by
  obtain ⟨i, hi⟩ := D.attained j
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩

variable [Fintype J] [Nonempty J]

/-- The correction G comprises the infinite place on a unit direction and
the Green terms on the primitive vectors at the finitely many bad primes. -/
def radius (G : J → I → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun j =>
    (D.top j).inf' (D.top_nonempty j) fun i => Real.exp (-G j i / D.m)

lemma radius_iff : r ≤ D.radius G ↔
    ∃ j, ∀ i, D.degree j i = D.m → r ≤ Real.exp (-G j i / D.m) := by
  simp [radius, le_sup'_iff, le_inf'_iff, top]

omit [Fintype I] [Fintype J] [Nonempty J] in
lemma ge_one : 1 ≤ (D.m : ℝ) := by exact_mod_cast D.positive

lemma radius_bounds (hB : 0 ≤ B) (hb : ∀ j i, |G j i| ≤ B) :
    Real.exp (-B) ≤ D.radius G ∧ D.radius G ≤ Real.exp B := by
  have hm := D.ge_one
  have hp : 0 < (D.m : ℝ) := by linarith
  constructor
  · refine D.radius_iff.mpr ⟨Classical.arbitrary _, fun i _ => ?_⟩
    rw [Real.exp_le_exp, le_div_iff₀ hp]
    nlinarith [(abs_le.mp (hb (Classical.arbitrary J) i)).2]
  · obtain ⟨j, hj⟩ := D.radius_iff.mp (le_refl (D.radius G))
    obtain ⟨i, hi⟩ := D.attained j
    refine (hj i hi).trans ?_
    rw [Real.exp_le_exp, div_le_iff₀ hp]
    nlinarith [(abs_le.mp (hb j i)).1]

/-- For t = log T, x = log |v|, the radius inequality is the entire height
test once t is large. Smaller degrees need no radius condition. -/
theorem criterion (hB : 0 ≤ B) (hb : ∀ j i, |G j i| ≤ B)
    (ht : (D.m : ℝ)*B + B ≤ t) :
    (∃ j, ∀ i, (D.degree j i : ℝ)*x + G j i ≤ (D.m : ℝ)*t) ↔
      Real.exp (x-t) ≤ D.radius G := by
  have hm := D.ge_one
  have hp : 0 < (D.m : ℝ) := by linarith
  rw [D.radius_iff]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, fun i hi => ?_⟩
    rw [Real.exp_le_exp, le_div_iff₀ hp]
    have h := hj i
    rw [hi] at h
    linarith
  · rintro ⟨j, hj⟩
    have hmax (i : I) (hi : D.degree j i = D.m) :
        (D.m : ℝ)*x + G j i ≤ (D.m : ℝ)*t := by
      have h := hj i hi
      rw [Real.exp_le_exp, le_div_iff₀ hp] at h
      linarith
    obtain ⟨k, hk⟩ := D.attained j
    have hx : x ≤ t + B := by
      apply le_of_mul_le_mul_left _ hp
      nlinarith [(abs_le.mp (hb j k)).1, hmax k hk]
    refine ⟨j, fun i => ?_⟩
    rcases (D.upper j i).eq_or_lt with he | hl
    · rw [he]
      exact hmax i he
    have hd : (D.degree j i : ℝ) + 1 ≤ D.m := by exact_mod_cast hl
    have ht' : 0 ≤ t := by nlinarith
    have hm' := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) (D.degree j i))
    nlinarith [(abs_le.mp (hb j i)).2, mul_le_mul_of_nonneg_right hd ht',
      mul_le_mul_of_nonneg_right hd hB]

private lemma exp_gap {a b u B : ℝ} (ha : a ≤ B) (hab : a-b ≤ u) (hu : 0 ≤ u) :
    Real.exp a - Real.exp b ≤ Real.exp B * u := by
  have h : 1 - Real.exp (b-a) ≤ u := by linarith [Real.add_one_le_exp (b-a)]
  calc
    _ = Real.exp a * (1 - Real.exp (b-a)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, show a + (b-a) = b by linarith]
    _ ≤ Real.exp a * u := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) hu

private lemma radius_gap {u : ℝ} (hB : 0 ≤ B) (hb : ∀ j i, |G j i| ≤ B)
    (hu : 0 ≤ u) (hg : ∀ j i, H j i - G j i ≤ u) :
    D.radius G - D.radius H ≤ Real.exp B * u := by
  have hm := D.ge_one
  have hp : 0 < (D.m : ℝ) := by linarith
  have h : D.radius G - Real.exp B * u ≤ D.radius H := by
    obtain ⟨j, hj⟩ := D.radius_iff.mp (le_refl (D.radius G))
    refine D.radius_iff.mpr ⟨j, fun i hi => ?_⟩
    have ha : -G j i / D.m ≤ B := by
      rw [div_le_iff₀ hp]
      nlinarith [(abs_le.mp (hb j i)).1]
    have hd : -G j i / D.m - -H j i / D.m ≤ u := by
      rw [← sub_div, div_le_iff₀ hp]
      nlinarith [hg j i]
    linarith [exp_gap ha hd hu, hj i hi]
  linarith

/-- A common modulus of continuity passes through both finite extrema. -/
theorem radius_change {u : ℝ} (hB : 0 ≤ B) (hb : ∀ j i, |G j i| ≤ B)
    (hc : ∀ j i, |H j i| ≤ B) (hu : 0 ≤ u) (hg : ∀ j i, |G j i - H j i| ≤ u) :
    |D.radius G - D.radius H| ≤ Real.exp B * u := by
  rw [abs_le]
  constructor
  · have h := D.radius_gap (H := G) hB hc hu (fun j i => (abs_le.mp (hg j i)).2)
    linarith
  · refine D.radius_gap hB hb hu fun j i => ?_
    linarith [(abs_le.mp (hg j i)).1]

end Degrees

end BeyondBox.TwistParameters
