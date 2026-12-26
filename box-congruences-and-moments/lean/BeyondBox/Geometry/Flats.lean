module

public import BeyondBox.Geometry.Slice

/-!
# Flat counts with multiplicity and geometric constants

The input is an indexed finite set and a map to the target. The indices,
not the distinct output values, are counted. A translate of an additive
subgroup is an affine flat over a prime field.
-/

@[expose] public section

noncomputable section

open Finset Module MeasureTheory Metric
open scoped Classical

namespace BeyondBox

variable {α W : Type*} [AddCommGroup W]

def slice (A : Finset α) (f : α → W) (T : AddSubgroup W) (b : W) :=
  A.filter (fun x => f x - b ∈ T)

theorem mem_slice {A : Finset α} {f : α → W} {T : AddSubgroup W} {b : W} {x : α} :
    x ∈ slice A f T b ↔ x ∈ A ∧ f x - b ∈ T := mem_filter

variable [Finite W]

def phi (A : Finset α) (f : α → W) (t : ℝ) : ℝ :=
  let := Fintype.ofFinite (AddSubgroup W × W)
  univ.sup' univ_nonempty fun c : AddSubgroup W × W =>
    ((slice A f c.1 c.2).card : ℝ) / Lattice.charge c.1 t

theorem slice_le (A : Finset α) (f : α → W) (t : ℝ) (T : AddSubgroup W) (b : W) :
    ((slice A f T b).card : ℝ) / Lattice.charge T t ≤ phi A f t := by
  let := Fintype.ofFinite (AddSubgroup W × W)
  exact le_sup' (fun c : AddSubgroup W × W =>
    ((slice A f c.1 c.2).card : ℝ) / Lattice.charge c.1 t) (mem_univ (T,b))

theorem phi_attained (A : Finset α) (f : α → W) (t : ℝ) :
    ∃ T : AddSubgroup W, ∃ b : W,
      phi A f t = ((slice A f T b).card : ℝ) / Lattice.charge T t := by
  let := Fintype.ofFinite (AddSubgroup W × W)
  obtain ⟨⟨T,b⟩, _, h⟩ := exists_mem_eq_sup' univ_nonempty
    (fun c : AddSubgroup W × W => ((slice A f c.1 c.2).card : ℝ) / Lattice.charge c.1 t)
  exact ⟨T,b,h⟩

theorem phi_nonneg (A : Finset α) (f : α → W) (t : ℝ) : 0 ≤ phi A f t :=
  (div_nonneg (Nat.cast_nonneg _) (Lattice.charge_pos ⊥ t).le).trans (slice_le A f t ⊥ 0)

theorem one_le_phi {A : Finset α} (hA : A.Nonempty) (f : α → W) (t : ℝ) :
    1 ≤ phi A f t := by
  obtain ⟨x, hx⟩ := hA
  have h : (slice A f ⊥ (f x)).Nonempty := ⟨x, mem_slice.mpr ⟨hx, by simp⟩⟩
  refine le_trans ?_ (slice_le A f t ⊥ (f x))
  simpa [Lattice.charge] using (Nat.one_le_cast.mpr h.card_pos :
    (1 : ℝ) ≤ (slice A f ⊥ (f x)).card)

theorem phi_translate (A : Finset α) (f : α → W) (b : W) (t : ℝ) :
    phi A (fun x => f x + b) t = phi A f t := by
  apply le_antisymm
  · obtain ⟨T,c,h⟩ := phi_attained A (fun x => f x + b) t
    rw [h]
    simpa [slice, sub_sub_eq_add_sub] using slice_le A f t T (c - b)
  · obtain ⟨T,c,h⟩ := phi_attained A f t
    rw [h]
    simpa [slice] using slice_le A (fun x => f x + b) t T (c + b)

namespace Lattice

def smallVolume (k : ℕ) : ℝ :=
  MeasureTheory.volume.real (ball (0 : Space (Fin k)) (1/2))

def largeVolume (n k : ℕ) : ℝ :=
  MeasureTheory.volume.real (closedBall (0 : Space (Fin k)) (Real.sqrt n + k * Real.sqrt n))

theorem smallVolume_pos (k : ℕ) : 0 < smallVolume k := by
  unfold smallVolume
  exact ENNReal.toReal_pos (isOpen_ball.measure_pos _ (nonempty_ball.mpr (by norm_num))).ne'
    measure_ball_lt_top.ne

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem smallVolume_eq :
    smallVolume (finrank ℝ E) = MeasureTheory.volume.real (ball (0 : E) (1/2)) := by
  let e := (stdOrthonormalBasis ℝ E).repr
  unfold smallVolume
  rw [← e.measurePreserving.measureReal_preimage measurableSet_ball.nullMeasurableSet,
    e.preimage_ball, map_zero]

theorem largeVolume_eq (n : ℕ) :
    largeVolume n (finrank ℝ E) = MeasureTheory.volume.real
      (closedBall (0 : E) (Real.sqrt n + finrank ℝ E * Real.sqrt n)) := by
  let e := (stdOrthonormalBasis ℝ E).repr
  unfold largeVolume
  rw [← e.measurePreserving.measureReal_preimage measurableSet_closedBall.nullMeasurableSet,
    e.preimage_closedBall, map_zero]

end Lattice

end BeyondBox
