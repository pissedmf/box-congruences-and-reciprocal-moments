module

public import BeyondBox.TwistCensus.Height

/-!
# Counting signed vectors and removing zero heights
-/

@[expose] public section

noncomputable section

open Real Finset Filter BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open scoped Classical

namespace BeyondBox.TwistCensus

def coord (R : ℝ) := Icc (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ)

def box (R : ℝ) := coord R ×ˢ coord R

lemma mem_coord {x : ℤ} {R : ℝ} (hx : |(x:ℝ)| ≤ R) : x ∈ coord R := by
  have hp : x.natAbs ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hx)
  exact mem_Icc.mpr (abs_le.mp (show |x| ≤ (⌊R⌋₊ : ℤ) by simpa using Int.ofNat_le.mpr hp))

lemma mem_box {R : ℝ} {v : Vec} (h : H v ≤ R) : v ∈ box R :=
  mem_product.mpr ⟨mem_coord (max_le_iff.mp h).1, mem_coord (max_le_iff.mp h).2⟩

def vectors (A B : ℤ) (α X : ℝ) : Finset Vec :=
  (box (hCost A B * sqrt X)).filter (Admits A B α X)

def good (A B : ℤ) (α X : ℝ) :=
  (vectors A B α X).filter fun v => 0 < hh A B v

variable {A B : ℤ} {α X : ℝ} {d : ℕ} {v : Vec}

lemma mem_vectors (hd : 4*A^3+27*B^2 ≠ 0) (ha : α ≤ 1/8) :
    v ∈ vectors A B α X ↔ Admits A B α X v :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_box (h.cuts hd ha).1,h⟩⟩

lemma mem_good (hd : 4*A^3+27*B^2 ≠ 0) (ha : α ≤ 1/8) :
    v ∈ good A B α X ↔ Admits A B α X v ∧ 0 < hh A B v := by
  rw [good, mem_filter, mem_vectors hd ha]

theorem row_to_vector (hd : 4*A^3+27*B^2 ≠ 0) (ha : α ≤ 1/8)
    (h : d ∈ positiveTwists X) {x : ℚ} (hx : x ∈ rows A B α X d) (s : Bool) :
    signed x s ∈ good A B α X ∧ D A B (signed x s) = d := by
  obtain ⟨hp,hu,hs⟩ := positiveTwists_mem.mp h
  obtain ⟨hm,he⟩ := point_squarePart (height_data hd) h hx
  have he' := (signed_value A B x s).trans he
  have hD := (split_of_eq hs hm he').1
  obtain ⟨_,hpos,hcut⟩ := (pointRows_mem (height_data hd) h).mp hx
  have hv : Valid A B (signed x s) :=
    ⟨(signed_regular x s).1, by rw [he']; positivity⟩
  refine ⟨(mem_good hd ha).mpr ⟨⟨hv, ?_, ?_⟩, ?_⟩, hD⟩
  · rwa [hD]
  · rwa [hh, hD, signed_arg]
  · rwa [hh, hD, signed_arg]

theorem good_card (hd : 4*A^3+27*B^2 ≠ 0) (ha : α ≤ 1/8)
    (h : d ∈ positiveTwists X) :
    ((good A B α X).filter fun v => D A B v = d).card =
      (rows A B α X d ×ˢ (univ : Finset Bool)).card := by
  symm
  refine card_bij (fun p _ => signed p.1 p.2) ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr (row_to_vector hd ha h (mem_product.mp hp).1 _)
  · intro p _ q _ he
    apply Prod.ext
    · simpa only [signed_arg] using congrArg arg he
    · simpa only [signed_side] using congrArg side he
  · intro v hv
    obtain ⟨hg, hD⟩ := mem_filter.mp hv
    obtain ⟨ha',hpos⟩ := (mem_good hd ha).mp hg
    have hx : arg v ∈ rows A B α X d := by
      apply (pointRows_mem (height_data hd) h).mpr
      change D A B v = d at hD
      rw [← hD]
      exact ⟨ha'.point, hpos, ha'.test⟩
    exact ⟨(arg v,side v),mem_product.mpr ⟨hx,mem_univ _⟩,arg_inverse ha'.reg⟩

theorem twice (hd : 4*A^3+27*B^2 ≠ 0) (ha : α ≤ 1/8) :
    2 * countA A B α X = ((good A B α X).card : ℝ) := by
  have he : ∀ v ∈ good A B α X, D A B v ∈ positiveTwists X := by
    intro v hv
    have h := ((mem_good hd ha).mp hv).1
    exact positiveTwists_mem.mpr ⟨h.dpos, h.le, h.split.2.1⟩
  rw [card_eq_sum_card_fiberwise he, Nat.cast_sum, countA, directionCount, directions, mul_sum]
  refine sum_congr rfl fun d h => ?_
  rw [good_card hd ha h, card_product]
  simp [rows, mul_comm]

/-- All nonpositive canonical heights are in one fixed box, uniformly
in the twist and the truncation. -/
theorem torsion (hd : 4*A^3+27*B^2 ≠ 0) (ha : α ≤ 1/8) :
    |2 * countA A B α X - (vectors A B α X).card| ≤ (box (hCost A B)).card := by
  have hs : vectors A B α X ⊆ good A B α X ∪ box (hCost A B) := by
    intro v h
    by_cases hv : 0 < hh A B v
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hv⟩)
    have he := (mem_vectors hd ha).mp h
    apply mem_union_right
    apply mem_box
    rw [hCost, ← Real.log_le_iff_le_exp (H_pos he.reg)]
    linarith [he.lower hd]
  have hu : ((vectors A B α X).card : ℝ) ≤ (good A B α X).card +
      ((box (hCost A B)).card : ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  have hl : (good A B α X).card ≤ (vectors A B α X).card := card_filter_le _ _
  rw [twice hd ha, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hl))]
  linarith

end BeyondBox.TwistCensus
