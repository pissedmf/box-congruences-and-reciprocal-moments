module

public import BeyondBox.Cut.Cost

/-!
# Partition into translated boxes with bounded flat counts

This is the finite covering step in A06, Lemma 6, in terms of the actual
flat factors. The proof is independent of the height conjecture, exterior
algebra and covolumes. Only a bound on strict chains of output subgroups
is needed. Intersecting the translates with the original grid removes
overhangs. The cover formulation permits the same shape for every piece.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.Cut

def cost (r : ℕ) (P : ℝ) := P * (1 + Real.log P) ^ r

theorem cost_one (r : ℕ) {P : ℝ} (hp : 1 ≤ P) : 1 ≤ cost r P :=
  one_le_mul_of_one_le_of_one_le hp
    (one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hp)))

theorem cost_step {P Q D q : ℝ} {k r : ℕ} (hp : 1 ≤ P) (hq : 1 ≤ Q)
    (hk : (k : ℝ) * Q ≤ D * P) (hr : 2 * D * q ^ r ≤ 1)
    (hd : 1 + Real.log Q ≤ q * (1 + Real.log P)) :
    ((2*k : ℕ) : ℝ) * cost r Q ≤ cost r P := by
  have hl := Real.log_nonneg hq
  have hl' := Real.log_nonneg hp
  have hp' := zero_le_one.trans hp
  have hq' := zero_le_one.trans hq
  have hx := pow_le_pow_left₀ (by linarith) hd r
  rw [mul_pow] at hx
  calc
    _ = 2 * ((k : ℝ) * Q) * (1 + Real.log Q)^r := by unfold cost; push_cast; ring
    _ ≤ 2 * (D * P) * (q^r * (1 + Real.log P)^r) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) hx (by positivity)
        (mul_nonneg (by norm_num) ((by positivity : 0 ≤ (k : ℝ) * Q).trans hk))
    _ = 2 * D * q^r * cost r P := by unfold cost; ring
    _ ≤ _ := mul_le_of_le_one_left (zero_le_one.trans (cost_one r hp)) hr

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Finite W]
  {m : ℕ} (H : Height W m) (a : (ι → ℤ) →+ W) {t : ℝ}

include H in
theorem normalized_cover (ht : 0 ≤ t) {r : ℕ}
    (hr : 2 * overhead (Fintype.card ι) * ratio (depth (Fintype.card ι) m)^r ≤ 1)
    (h : Widths ι) :
    ∃ (g : Widths ι) (C : Finset (ι → ℤ)), g.grid ⊆ h.grid ∧ Covers h.grid g.grid C ∧
      (C.card : ℝ) ≤ cost r (phi h.grid a t) ∧
      phi g.grid a t ≤ threshold (Fintype.card ι) m := by
  have hφ := one_le_phi h.grid_nonempty a t
  rcases le_or_gt (phi h.grid a t) (threshold (Fintype.card ι) m) with he | he
  · exact ⟨h, {0}, Subset.rfl, fun x hx => ⟨0, mem_singleton_self _, by simpa using hx⟩,
      by simpa using cost_one r hφ, he⟩
  obtain ⟨k,hk,hsize,hdrop⟩ := choose_step he
  obtain ⟨g,C,hs,hcov,hc,hp⟩ := step H h a ht hk hsize
  obtain ⟨f,E,hf,he',hE,hsmall⟩ := normalized_cover ht hr g
  obtain ⟨U,hU,hu⟩ := hcov.chain he'
  have hq := one_le_phi g.grid_nonempty a t
  refine ⟨f,U,hf.trans hs.1,hU,?_,hsmall⟩
  refine (Nat.cast_le.mpr hu).trans ?_
  rw [Nat.cast_mul]
  exact (mul_le_mul (Nat.cast_le.mpr hc) hE (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
    (cost_step hφ hq hp hr (hdrop _ hq hp))
termination_by h.grid.card
decreasing_by exact card_lt_card hs

/-- The constants are uniform in the entries, the prime, and all widths. -/
theorem uniform_cover (n m : ℕ) :
    ∃ (r : ℕ) (B : ℝ), 1 ≤ B ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
      ∀ (W : Type) [AddCommGroup W] [Finite W], Height W m →
      ∀ (a : (ι → ℤ) →+ W) (t : ℝ), 0 ≤ t → ∀ h : Widths ι,
      ∃ (g : Widths ι) (C : Finset (ι → ℤ)), g.grid ⊆ h.grid ∧ Covers h.grid g.grid C ∧
        (C.card : ℝ) ≤ cost r (phi h.grid a t) ∧ phi g.grid a t ≤ B := by
  obtain ⟨r,hr⟩ := power_exists n m
  refine ⟨r, threshold n m, threshold_one n m, ?_⟩
  intro ι _ _ he W _ _ H a t ht h
  subst n
  exact normalized_cover H a ht hr h

end BeyondBox.Cut
