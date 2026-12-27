module

public import BeyondBox.LocalAssembly.Cells

/-!
# The same marked comparison admits modulus-dependent rectangles and a fine mesh
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly


open BeyondBox.LocalTitchmarsh BeyondBox.MarkedComparison BeyondBox.MarkedThreshold Real

variable {ι : Type*} [Fintype ι] [Nonempty ι] {Q X k f : ℕ} {I : ι → Segment}
  {M α : ι → ℝ} {D L η ρ ε : ℝ} {s : ℤ}

theorem clipped_upper {a b : ℕ} (h : a ≤ b) (l r : ℕ) (c : Option Bool) :
    Partition.rightEnd a b l r c ≤ b := by
  rcases c with _ | (_|_) <;>
    simp only [Partition.rightEnd, Partition.rightCut, Partition.leftCut] <;> omega

namespace Setup

variable (z : Setup Q X I M α s D L ρ η) (k : ℕ) (g : ℕ → Subboxes I)

def three : Cells Q I (layout X L ρ η α) k (Option Bool) :=
  fun u => Partition.threeCells (axes_eq z.h.modulus I _) (left_le_right Q I _)
    (fun y => left Q (g (y none)).val (((layout X L ρ η α).search (k+1)).coord u.val.1))
    (fun y => right Q (g (y none)).val (((layout X L ρ η α).search (k+1)).coord u.val.1))

theorem three_valid (hc : 3 ≤ L^f) : Valid (z.three k g) L f where
  card := by
    intro u y
    unfold three
    rw [Partition.threeCells_card]
    simpa using hc
  upper := fun _ _ _ _ => clipped_upper (left_le_right _ _ _) _ _ _

theorem refines : (z.atlas k (z.three k g) false).refines none (targetCells g) := by
  let S := (layout X L ρ η α).search (k+1)
  have h := Search.subbox_refines S (Slot.block ι false) (slots k)
    (z.e.cartesian z.h z.hl).positive none (left Q I) (right Q I)
    (fun q => left Q (g q).val) (fun q => right Q (g q).val)
    (fun u => axes_eq z.h.modulus I _) (fun u => left_le_right Q I _)
  obtain ⟨flag, hflag⟩ := h
  exact ⟨flag, hflag⟩

def mesh (ε : ℝ) : Cells Q I (layout X L ρ η α) k ℕ :=
  fun u => Partition.grid (axes_eq z.h.modulus I _)
    (base Q M (((layout X L ρ η α).search (k+1)).coord u.val.1)) ε

theorem mesh_valid (he : 0 < ε) (hf : 2/ε+1 ≤ L^f) : Valid (z.mesh k ε) L f where
  card := fun _ y => (Partition.grid_card (axes_eq z.h.modulus I _)
    (base_positive z.h _) he (base_upper z.h _) y).trans hf
  upper := fun _ _ _ _ => min_le_left _ _

theorem narrow (he : 0 ≤ ε) : (z.atlas k (z.mesh k ε) false).narrow ε :=
  Search.grid_narrow ((layout X L ρ η α).search (k+1)) (Slot.block ι false) (slots k)
    (z.e.cartesian z.h z.hl).positive (left Q I) (right Q I) (base Q M) ε
    (fun _ => axes_eq z.h.modulus I _) (base_positive z.h) he (base_lower z.h)

theorem decode :
    ∃ f : _ → Option (ℕ × Valuations ι (SiftTuples.logPrimes (L^ρ))),
      ∀ t b, kernel (z.atlas k (z.three k g) false) t b ≠ 0 →
        f b = displayed (SiftTuples.logPrimes (L^ρ)) g t := by
  let w : ℕ := ⌊exp (L^ρ)⌋₊
  have hp := z.positive
  have hw : 0 < w := Nat.floor_pos.mpr (one_le_exp (by positivity))
  have hu : log w ≤ L^ρ := (log_le_iff_le_exp (Nat.cast_pos.mpr hw)).mpr
    (Nat.floor_le (exp_pos _).le)
  have ht (u : Slot ι) : log w ≤ (layout X L ρ η α).lower u :=
    hu.trans ((rpow_le_rpow_of_exponent_le z.one
      (show ρ ≤ ρ+η by linarith [z.pos])).trans (z.low u))
  refine atlas_decoder (w := w) g z.h.modulus (z.faithful k _ false)
    (z.fixed k _ false) (z.refines k g) ?_ ?_
  · intro u _ i
    exact Layout.above _ _ ht i
  · intro p h
    exact ⟨(SiftTuples.logPrimes_mem.mp h).1, Nat.le_of_lt_succ
      (mem_range.mp (mem_filter.mp h).1)⟩

end Setup

end BeyondBox.LocalAssembly
