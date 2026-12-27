module

public import BeyondBox.TwistCensus.Envelope
public import BeyondBox.TwistCensus.DegreeOne

/-!
# The actual one-point census and both height cutoffs
-/

@[expose] public section

noncomputable section

open Real Finset Filter BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames Topology
open scoped Classical

namespace BeyondBox.TwistCensus

variable {A B : ℤ} {n : ℕ} {P : Type} {J : Finset (Fin n)} {T : Profiles n P}
  {α X η : ℝ} (L : Labels A B J T)

def error (A B : ℤ) := max (canonicalC A B) ((box (hCost A B)).card : ℝ)

/-- A single constant controls the ball, the real branch neighborhoods
and the profile's linear factors. Both packing bounds use the actual
moving cutoff, even in the small-twist sublevel. -/
def census (F : Fan A B) (hd : 4*A^3+27*B^2 ≠ 0) (ha : α ≤ 1/8)
    (hη : 0 < η) (hX : 0 < X) :
    Census T Vec J α η X (cost F L.C) (error A B) where
  envelope := envelope L η X
  d := realD A B
  height := H
  hh := hh A B
  twist := by
    intro p v h
    obtain ⟨hv, hx, _⟩ := of_envelope L h
    exact ⟨Nat.cast_pos.mpr hv.dpos,hx⟩
  positive := fun _ _ h => H_pos (of_envelope L h).1.reg
  compare := fun _ _ h => ((of_envelope L h).1.upper hd).trans
    (add_le_add le_rfl (le_max_left _ _))
  linear := fun _ _ h => linear L F (of_envelope L h).1 (of_envelope L h).2.2
  pack := fun p _ => packing L F p _ hd ha hX
    (fun _ h => (moving_iff L hd ha).mp h)
  small := by
    intro p _
    have h : 0 < η^2*X := by positivity
    have hs : sqrt (η^2*X) = η * sqrt X := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hη.le]
    rw [← hs]
    exact packing L F p _ hd ha h (fun _ hx => low_bound L hd ha hx)

theorem count_eq (F : Fan A B) (hd : 4*A^3+27*B^2 ≠ 0) (ha : α ≤ 1/8)
    (hη : 0 < η) (hX : 0 < X)
    (hc : ∀ v, Admits A B α X v → ∀ p : P, sq A B v = T.m p →
      p ∈ T.full (4*α) η X) :
    (census L F hd ha hη hX).vectorCount = ((vectors A B α X).card : ℝ) := by
  have hmem : ∀ v ∈ vectors A B α X, label L v ∈ T.full (4*α) η X := by
    intro v hv
    have ht := (mem_vectors hd ha).mp hv
    exact hc v ht _ (sq_label L ht.toValid)
  rw [Census.vectorCount, card_eq_sum_card_fiberwise hmem, Nat.cast_sum]
  refine sum_congr rfl fun p _ => ?_
  have he : (census L F hd ha hη hX).counted p =
      (vectors A B α X).filter fun v => label L v = p := by
    ext v
    rw [mem_filter, mem_vectors hd ha]
    exact moving_iff L hd ha
  rw [he]

/-- All the physical inputs to the direction sieve follow from the
root labels, the nonsingularity of the fixed curve and the exponent range. -/
theorem physical (hd : 4*A^3+27*B^2 ≠ 0) (ha : 0 < α) (hb : α ≤ 1/8) :
    Physical L α := by
  obtain ⟨F⟩ := fan_exists hd
  refine ⟨cost F L.C, error A B, lt_of_lt_of_le (by norm_num) (cost_one F L.C), ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with η hη hη'
  have hp : 0 < η := hη
  have hl : η < 1 := hη'
  filter_upwards [captures T hd ha hb hp hl.le, eventually_gt_atTop (0:ℝ)] with X hc hX
  refine ⟨{
    census := census L F hd hb hp hX
    torsion := ?_
    window := ?_
  }⟩
  · rw [count_eq L F hd hb hp hX hc]
    exact (torsion hd hb).trans (le_max_right _ _)
  · intro p _ v
    rw [Census.window, mem_filter]
    exact real_iff L hX

end BeyondBox.TwistCensus
