module

public import BeyondBox.Geometry.Flats

/-!
# Every determinant is controlled by a flat count

We use a ball of radius one half. Its open diameter bound is strict, so every
coordinate span fits an integer interval, including an interval of width one.
-/

@[expose] public section

noncomputable section

open Finset Module MeasureTheory Metric
open scoped Classical

namespace BeyondBox.Widths

variable {ι W : Type*} [Fintype ι] (h : Widths ι)
  (U : Submodule ℝ (Space ι)) [AddCommGroup W] (a : (ι → ℤ) →+ W)

def direction : AddSubgroup W := (a.comp (h.digits U)).range

/-- The exponential of the paper's determinant degree in a scaled section. -/
def score (t : ℝ) : ℝ :=
  1 / (Lattice.charge (h.direction U a) t * ZLattice.covolume (h.lattice U) volume)

theorem digit_range {x : U} {v w : h.lattice U}
    (hv : (v : U) + x ∈ ball 0 (1/2)) (hw : (w : U) + x ∈ ball 0 (1/2)) (i : ι) :
    h.digits U v i - h.digits U w i < (h.side i : ℤ) := by
  have he : ‖v-w‖ < 1 := by
    change ‖(v : U) - (w : U)‖ < 1
    rw [← dist_eq_norm, ← dist_add_right _ _ x]
    have h₁ := dist_triangle ((v : U) + x) 0 ((w : U) + x)
    rw [dist_comm 0] at h₁
    linarith [mem_ball.mp hv, mem_ball.mp hw]
  have h₁ := h.digit_le (h.digits U (v-w)) i
  rw [norm_digits, map_sub, Pi.sub_apply] at h₁
  have h₂ := (le_abs_self _).trans_lt (h₁.trans_lt
    ((mul_lt_mul_of_pos_right he (h.positive i)).trans_eq (one_mul _)))
  exact_mod_cast h₂

variable [DecidableEq ι]

/-- Put a finite cluster into the original box using a single integer shift. -/
theorem cluster {x : U} (T : Finset (h.lattice U))
    (hT : ∀ v ∈ T, (v : U) + x ∈ ball 0 (1/2)) :
    ∃ c : ι → ℤ, ∀ v ∈ T, h.digits U v - c ∈ h.grid := by
  rcases T.eq_empty_or_nonempty with rfl | ht
  · exact ⟨0, by simp⟩
  choose m hm hmin using fun i => exists_min_image T (fun v => h.digits U v i) ht
  refine ⟨fun i => h.digits U (m i) i, fun v hv => (h.mem_grid _).mpr ?_⟩
  intro i
  exact ⟨sub_nonneg.mpr (hmin i v hv), h.digit_range U (hT v hv) (hT _ (hm i)) i⟩

theorem cluster_card {x : U} (T : Finset (h.lattice U))
    (hT : ∀ v ∈ T, (v : U) + x ∈ ball 0 (1/2)) :
    ∃ b : W, T.card ≤ (slice h.grid a (h.direction U a) b).card := by
  obtain ⟨c, hc⟩ := h.cluster U T hT
  refine ⟨-a c, card_le_card_of_injOn (fun v => h.digits U v - c) ?_ ?_⟩
  · intro v hv
    refine mem_slice.mpr ⟨hc v hv, ?_⟩
    rw [map_sub, sub_neg_eq_add, sub_add_cancel]
    exact ⟨v, rfl⟩
  · exact fun _ _ _ _ he => h.digits_injective U (sub_left_inj.mp he)

variable [Finite W] [IsZLattice ℝ (h.lattice U)]

omit [DecidableEq ι] in
theorem score_pos (t : ℝ) : 0 < h.score U a t :=
  one_div_pos.mpr (mul_pos (Lattice.charge_pos _ _) (ZLattice.covolume_pos _ _))

/-- Lemma 2.1 with the exact reciprocal-volume constant. -/
theorem determinant_le (b : W) (t : ℝ) :
    h.score U a t ≤ (Lattice.smallVolume (finrank ℝ U))⁻¹ *
      phi h.grid (fun z => a z + b) t := by
  rw [phi_translate]
  have hd := Lattice.charge_pos (h.direction U a) t
  have hc := ZLattice.covolume_pos (h.lattice U) volume
  have hs := Lattice.smallVolume_pos (finrank ℝ U)
  have hb : Lattice.smallVolume (finrank ℝ U) ≤
      phi h.grid a t * Lattice.charge (h.direction U a) t *
        ZLattice.covolume (h.lattice U) volume := by
    rw [Lattice.smallVolume_eq]
    apply Lattice.measure_le_of_card_le volume (h.lattice U) measurableSet_ball
      (mul_nonneg (phi_nonneg _ _ _) hd.le)
    intro x T hT
    obtain ⟨c, he⟩ := h.cluster_card U a T hT
    exact (Nat.cast_le.mpr he).trans ((div_le_iff₀ hd).mp (slice_le h.grid a t _ c))
  rw [score, div_le_iff₀ (mul_pos hd hc), inv_mul_eq_div]
  rw [div_mul_eq_mul_div, le_div_iff₀ hs, one_mul, ← mul_assoc]
  exact hb

end BeyondBox.Widths
