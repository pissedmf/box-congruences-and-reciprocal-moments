module

public import BeyondBox.ProgressionShift.Base

/-!
# The shift box and its common interior
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProgressionShift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem grid_card (h : Widths ι) :
    h.grid.card = ∏ i, h.side i := by
  simp [Widths.grid, BoxMoments.card_box]

theorem grid_pos (h : Widths ι) : h.grid.Nonempty :=
  ⟨0, (h.mem_grid 0).mpr fun i => ⟨le_rfl, by simpa using h.pos i⟩⟩

/-- Integer ceiling of the side lengths divided by the square of the shift length. -/
def small (h : Widths ι) (U : ℕ) : Widths ι :=
  ⟨fun i => (h.side i - 1) / U^2 + 1, fun _ => Nat.succ_pos _⟩

theorem small_card (h : Widths ι) {U : ℕ} (hU : 0 < U) :
    h.grid.card ≤ (small h U).grid.card * U^(2 * Fintype.card ι) := by
  rw [grid_card, grid_card, pow_mul, ← card_univ, ← prod_const, ← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
  intro i _
  change h.side i ≤ ((h.side i - 1) / U ^ 2 + 1) * U ^ 2
  have hp := (Nat.div_lt_iff_lt_mul (show 0 < U^2 by positivity)).mp
    (Nat.lt_succ_self ((h.side i - 1) / U^2))
  change h.side i - 1 < ((h.side i - 1) / U ^ 2 + 1) * U ^ 2 at hp
  omega

theorem small_side (h : Widths ι) {U : ℕ} (hU : 0 < U) {z : ι → ℤ}
    (hz : z ∈ (small h U).grid) (i : ι) :
    0 ≤ z i ∧ (z i).toNat * U^2 < h.side i := by
  obtain ⟨hz0,hz1⟩ := ((small h U).mem_grid z).mp hz i
  have hz2 : (z i).toNat ≤ (h.side i - 1) / U^2 := by
    simp only [small,Nat.cast_add,Nat.cast_one] at hz1
    omega
  exact ⟨hz0, lt_of_le_of_lt ((Nat.le_div_iff_mul_le (by positivity)).mp hz2)
    (Nat.sub_lt (h.pos i) Nat.one_pos)⟩

theorem small_subset (h : Widths ι) {U : ℕ} (hU : 0 < U) :
    (small h U).grid ⊆ h.grid := by
  intro z hz
  apply (h.mem_grid z).mpr
  intro i
  obtain ⟨h0,h1⟩ := small_side h hU hz i
  have hh := Nat.le_mul_of_pos_right (z i).toNat (show 0 < U^2 by positivity)
  exact ⟨h0, by omega⟩

/-- A large box of digits that remain in the grid after the proposed shift. -/
theorem interior (h : Widths ι) {U : ℕ} (hU : 0 < U) {z : ι → ℤ}
    (hz : z ∈ (small h U).grid) {u : ℕ} (hu : u ≤ U) :
    ∃ g : Widths ι, g.grid ⊆ h.grid ∧ (∀ x ∈ g.grid, x + u • z ∈ h.grid) ∧
      (h.grid.card : ℝ) - g.grid.card ≤ Fintype.card ι * (h.grid.card : ℝ) / U := by
  let r := fun i => u * (z i).toNat
  have hr (i : ι) : r i * U < h.side i := calc
    r i * U ≤ U * (z i).toNat * U := by unfold r; gcongr
    _ = (z i).toNat * U^2 := by ring
    _ < h.side i := (small_side h hU hz i).2
  have hr' (i : ι) := lt_of_le_of_lt (Nat.le_mul_of_pos_right (r i) hU) (hr i)
  let g : Widths ι := ⟨fun i => h.side i - r i, fun i => Nat.sub_pos_of_lt (hr' i)⟩
  have he (i : ι) : (g.side i : ℤ) = h.side i - r i := Int.ofNat_sub (hr' i).le
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x hx
    apply (h.mem_grid x).mpr
    intro i
    obtain ⟨h1,h2⟩ := (g.mem_grid x).mp hx i
    rw [he] at h2
    exact ⟨h1,by omega⟩
  · intro x hx
    apply (h.mem_grid _).mpr
    intro i
    obtain ⟨h1,h2⟩ := (g.mem_grid x).mp hx i
    rw [he] at h2
    have e : ((u • z) i) = (r i : ℤ) := by
      simp [r, Int.toNat_of_nonneg (small_side h hU hz i).1]
    rw [Pi.add_apply, e]
    omega
  · have hU1 : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U from hU)
    have hU0 : (0:ℝ) < U := by positivity
    have ht : -(1 / (U : ℝ)) ≥ -1 := neg_le_neg ((div_le_one hU0).mpr hU1)
    have hv : (1 + -(1 / (U:ℝ))) ^ Fintype.card ι * (h.grid.card : ℝ) ≤ g.grid.card := by
      rw [grid_card, grid_card, Nat.cast_prod, Nat.cast_prod, ← card_univ, ← prod_const,
        ← prod_mul_distrib]
      apply prod_le_prod₀
      · intro i _
        exact mul_nonneg (by linarith) (by positivity)
      · intro i _
        change _ ≤ ((h.side i - r i : ℕ) : ℝ)
        rw [Nat.cast_sub (hr' i).le]
        have hd : (r i : ℝ) * U ≤ h.side i := by exact_mod_cast (hr i).le
        field_simp
        linarith
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / (U : ℝ)) by linarith) (Fintype.card ι)
    have hf := le_trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg h.grid.card)) hv
    field_simp at hf ⊢
    linarith only [hf]

end BeyondBox.ProgressionShift
