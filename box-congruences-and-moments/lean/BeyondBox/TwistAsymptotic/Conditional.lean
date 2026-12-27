module

public import BeyondBox.TwistAsymptotic.Correction
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Conditional count and correction for arbitrary fixed height cutoffs
-/

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- Except on T, every exceptional direction participates in an independent pair. -/
def PairCover (E : Finset ℕ) (S : ℕ → Finset ℚ) (Z P : ℝ) : Prop :=
  ∃ (T : Finset ℕ) (U : Finset ((ℕ × ℚ) × ℚ)), T ⊆ E ∧ directions T S ≤ Z ∧
    (U.card : ℝ) ≤ P ∧ ∀ d ∈ E, d ∉ T → ∀ x ∈ S d, ∃ y, ((d, x), y) ∈ U

theorem pair_cover_cost {E : Finset ℕ} {S : ℕ → Finset ℚ} {Z P : ℝ}
    (h : PairCover E S Z P) : directions E S ≤ Z + P := by
  obtain ⟨T, U, ht, hz, hp, hi⟩ := h
  let V := (E \ T).sigma S
  have hsub : V.image (fun p => (p.1, p.2)) ⊆ U.image Prod.fst := by
    intro p he
    obtain ⟨⟨d, x⟩, hv, rfl⟩ := mem_image.mp he
    obtain ⟨hd, hx⟩ := mem_sigma.mp hv
    obtain ⟨hd, hdt⟩ := mem_sdiff.mp hd
    obtain ⟨y, hy⟩ := hi d hd hdt x hx
    exact mem_image.mpr ⟨((d, x), y), hy, rfl⟩
  have hinj : Set.InjOn (fun p : Σ _ : ℕ, ℚ => (p.1, p.2)) (V : Set (Σ _ : ℕ, ℚ)) := by
    rintro ⟨d, x⟩ _ ⟨e, y⟩ _ he
    cases he
    rfl
  have hcard : V.card ≤ U.card := by
    rw [← card_image_of_injOn hinj]
    exact (card_le_card hsub).trans card_image_le
  have hcount : directions (E \ T) S ≤ P := by
    rw [directions, ← Nat.cast_sum, ← card_sigma]
    exact le_trans (by exact_mod_cast hcard : (V.card : ℝ) ≤ (U.card : ℝ)) hp
  rw [add_comm]
  refine le_trans ?_ (add_le_add hcount hz)
  rw [directions, directions, directions, sum_sdiff ht]

def rescale (S : ℝ → ℝ → ℕ → Finset ℚ) (c X : ℝ) (k : ℕ) :=
  S (c / (k : ℝ) ^ 2 - 1 / 8) X

@[simp] theorem rescale_one (S : ℝ → ℝ → ℕ → Finset ℚ) (c X : ℝ) :
    rescale S c X 1 = S (c - 1 / 8) X := by simp [rescale]

def MultiplicityData (D : ℝ → Finset ℕ) (S : ℝ → ℝ → ℕ → Finset ℚ) (w : ℕ) (c : ℝ) : Prop :=
  ∃ C Z P : ℝ, 0 ≤ Z ∧ ∀ᶠ X in atTop, ∃ E,
    LineRows w c C (D X) E (rescale S c X) ∧
    PairCover E (S (c - 1 / 8) X) Z (P * X ^ (1 / 3 : ℝ))

theorem correction_bound {D : ℝ → Finset ℕ} {S : ℝ → ℝ → ℕ → Finset ℚ}
    {w : ℕ} {c : ℝ} (hc : 0 < c) (h : MultiplicityData D S w c) :
    ∃ C : ℝ, ∀ᶠ X : ℝ in atTop,
      |moebiusTotal (cap c) (fun k => directions (D X) (rescale S c X k)) -
        (w : ℝ) * twists (D X) (S (c - 1 / 8) X)| ≤ C * X ^ (1 / 3 : ℝ) := by
  obtain ⟨C, Z, P, hz, hh⟩ := h
  refine ⟨((cap c : ℝ) + w) * (Z + P), ?_⟩
  filter_upwards [hh, eventually_ge_atTop (1 : ℝ)] with X hx hX
  obtain ⟨E, hl, he⟩ := hx
  have hrow := finite_correction hc hl
  rw [rescale_one] at hrow
  refine le_trans hrow ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (pair_cover_cost he).trans ?_
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right hz (Real.one_le_rpow hX (by norm_num))) le_rfl

theorem first_error {D : ℝ → Finset ℕ} {S : ℝ → ℝ → ℕ → Finset ℚ}
    {w : ℕ} {α : ℝ} (hα : 0 < α) (ha : α < 3 / 8)
    (h : MultiplicityData D S w (1 / 8 + α)) :
    ∃ C : ℝ, ∀ᶠ X : ℝ in atTop,
      |directions (D X) (S α X) - (w : ℝ) * twists (D X) (S α X)| ≤ C * X ^ (1 / 3 : ℝ) := by
  obtain ⟨C, he⟩ := correction_bound (by linarith) h
  have hi : Ioc 0 (1 : ℕ) = {1} := by ext k; simp only [mem_Ioc, mem_singleton]; omega
  have hcap : cap (1 / 8 + α) = 1 := cap_one (by linarith) (by linarith)
  refine ⟨C, ?_⟩
  rw [hcap] at he
  simpa [moebiusTotal, hi, ArithmeticFunction.moebius_apply_one,
    show (1 / 8 : ℝ) + α - 1 / 8 = α by ring] using he

theorem conditional_asymptotic {D : ℝ → Finset ℕ} {S : ℝ → ℝ → ℕ → Finset ℚ}
    {A B : ℚ} {R : Finset ℚ} {ℓ j : ℕ} {α K : ℝ} (hα : 0 < α) (ha : α ≤ 1 / 8)
    (hR : RootSet A B R) (h : ∀ᶠ X in atTop, ∀ d ∈ D X, Eligible A B R (S α X d))
    (hm : MultiplicityData D S (R.card + 1) (1 / 8 + α))
    (hA : Tendsto (fun X => directions (D X) (S α X) / mainScale ℓ X) atTop
      (𝓝 (((R.card + 1 : ℕ) : ℝ) * K * poly ℓ j (4 * α)))) :
    Tendsto (fun X => twists (D X) (S α X) / mainScale ℓ X) atTop
      (𝓝 (K * poly ℓ j (4 * α))) := by
  obtain ⟨C, he⟩ := first_error hα (by linarith) hm
  rw [mul_assoc] at hA
  refine direction_transfer (by positivity) hA
    (power_log_negligible (show (1 / 3 : ℝ) < 1 / 2 by norm_num) C 0 ℓ) ?_
  filter_upwards [h, he] with X hh hx
  refine ⟨count_lower hR hh, ?_⟩
  rw [pow_zero, mul_one]
  linarith [(abs_le.mp hx).2]

end BeyondBox.TwistAsymptotic
