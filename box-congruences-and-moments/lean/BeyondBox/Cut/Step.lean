module

public import BeyondBox.Cut.Shift

/-!
# One cut decreases every large flat count

There is one common shorter width, independent of which translates are
needed to cover the grid and independent of all later choices of equations.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.Cut

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W]
  [Finite W] {m k : ℕ} (H : Height W m)
  (h : Widths ι) (a : (ι → ℤ) →+ W) {t : ℝ}

theorem narrow {w : ι → ℤ} (hk : 1 ≤ k) (hw : Short h k w)
    (j : ι) (hj : (h.side j : ℤ) ≤ 2 * k * |w j|) :
    ∃ (g : Widths ι) (C : Finset (ι → ℤ)), (g.side j : ℤ) = |w j| ∧ g.grid ⊂ h.grid ∧
      Covers h.grid g.grid C ∧ C.card ≤ 2*k := by
  have hp : 0 < (h.side j : ℤ) := by exact_mod_cast h.pos j
  have hn : 0 < |w j| := by
    by_contra! hl
    have hz := le_antisymm hl (abs_nonneg _)
    rw [hz, mul_zero] at hj
    omega
  have hl : |w j| < h.side j :=
    lt_of_le_of_lt (le_mul_of_one_le_left hn.le (by exact_mod_cast hk)) (hw j)
  let g : Widths ι := ⟨fun i => if i = j then (w j).natAbs else h.side i,
    fun i => by split; exact Int.natAbs_pos.mpr (abs_pos.mp hn); exact h.pos i⟩
  have hgj : (g.side j : ℤ) = |w j| := by simp [g]
  have hgi (i : ι) (hi : i ≠ j) : g.side i = h.side i := by simp [g,hi]
  let f (r : ℕ) (i : ι) : ℤ := if i = j then |w j| * r else 0
  refine ⟨g, (range (2*k)).image f, hgj, ?_, ?_, card_image_le.trans (card_range _).le⟩
  · have hs : g.grid ⊆ h.grid := by
      intro x hx
      refine (h.mem_grid _).mpr fun i => ?_
      have hx' := (g.mem_grid _).mp hx i
      by_cases he : i = j
      · subst i
        omega
      · rwa [← hgi i he]
    apply (ssubset_iff_of_subset hs).mpr
    let x (i : ι) := if i = j then |w j| else (0 : ℤ)
    refine ⟨x, (h.mem_grid _).mpr ?_, ?_⟩
    · intro i
      have := h.pos i
      unfold x
      split <;> subst_vars <;> omega
    · intro hx
      have hz := (g.mem_grid _).mp hx j
      simp [x,hgj] at hz
  · intro x hx
    have he := (h.mem_grid _).mp hx j
    let q := x j / |w j|
    have hq := Int.ediv_nonneg he.1 hn.le
    have hq' : q < 2 * k := (Int.ediv_lt_iff_lt_mul hn).mpr (he.2.trans_le hj)
    have e : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
    refine ⟨f q.toNat, mem_image_of_mem _ (mem_range.mpr (by omega)),
      (g.mem_grid _).mpr ?_⟩
    intro i
    by_cases hi : i = j
    · subst i
      simp only [Pi.sub_apply, f, ite_true, hgj, e, q, ← Int.emod_def]
      exact ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩
    · simpa [f, hi, hgi i hi] using (h.mem_grid _).mp hx i

theorem charge_ge_one (G : AddSubgroup W) (ht : 0 ≤ t) : 1 ≤ Lattice.charge G t :=
  Real.one_le_rpow (Nat.one_le_cast.mpr Nat.card_pos) ht

include H in
theorem step (ht : 0 ≤ t) (hk : 1 ≤ k)
    (hφ : (k : ℝ) ^ Fintype.card ι * (overhead (Fintype.card ι) * k)^m <
      phi h.grid a t) :
    ∃ (g : Widths ι) (C : Finset (ι → ℤ)), g.grid ⊂ h.grid ∧ Covers h.grid g.grid C ∧ C.card ≤ 2*k ∧
      (k : ℝ) * phi g.grid a t ≤ overhead (Fintype.card ι) * phi h.grid a t := by
  obtain ⟨G,hG,hcommon⟩ := common H h a t ht hk
  obtain ⟨b,he⟩ := density_at h a t G
  have hn : (k : ℝ)^Fintype.card ι < density h a t G := by
    have hd := zero_lt_one.trans_le (one_le_overhead (Fintype.card ι))
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    exact lt_of_mul_lt_mul_right (hφ.trans_le hG) (by positivity)
  have hc : k^Fintype.card ι < (slice h.grid a G b).card := by
    have hi := hn.trans_le (le_mul_of_one_le_right (density_nonneg h a t G) (charge_ge_one G ht))
    rw [← he] at hi
    exact_mod_cast hi
  obtain ⟨v,hv,ha,hs⟩ := short_difference h a G b hk hc
  obtain ⟨w,hw,hws,j,hj⟩ := enlarge h a hk hv ha hs
  obtain ⟨g,C,hgj,hsub,hcov,hc⟩ := narrow h hk hws j hj
  refine ⟨g,C,hsub,hcov,hc,?_⟩
  obtain ⟨T,hT⟩ := max_density g a t
  rw [← hT]
  rcases lt_or_ge (phi h.grid a t) (k * density h a t T) with hr | hr
  · exact shift_density a t hws hgj hsub.1 T (hcommon T hr hw)
  · exact (mul_le_mul_of_nonneg_left (density_mono h a t T hsub.1) (by positivity)).trans
      (hr.trans (le_mul_of_one_le_left (phi_nonneg _ _ _) (one_le_overhead _)))

end BeyondBox.Cut
