module

public import BeyondBox.FieldProducts.Radical

/-!
# Independent extensions with fixed and growing multiplicity
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.FieldProducts

/-- Supply at a single exponent. The D04 squarefree theorem gives b = 5/9. -/
def Supply (good : ℕ → Prop) (b : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ Y : ℝ in atTop, C * Y ^ b ≤ ((rootsUpTo good Y).card : ℝ)

/-- A fixed number of independent extensions costs only a constant factor. -/
theorem many_fixed (good : ℕ → Prop) (sq : ∀ n, good n → Squarefree n)
    {b : ℝ} (hb : 0 < b) (supply : Supply good b) (h : ℕ) :
    ∃ c > (0 : ℝ), ∀ᶠ X : ℝ in atTop,
      c * X ^ b ≤ ((radicands good h X).card : ℝ) := by
  obtain ⟨C, hC, sup⟩ := supply
  obtain ⟨Y, hs, hb'⟩ := (sup.and ((tendsto_rpow_atTop hb).eventually
    (eventually_ge_atTop ((h : ℝ) / C)))).exists
  let u := rootsUpTo good Y
  have hu (a) (ha : a ∈ u) : 2 ≤ a ∧ good a := ⟨(roots_mem ha).1, (roots_mem ha).2.1⟩
  have hn : (h : ℝ) ≤ u.card :=
    ((div_le_iff₀' hC).mp hb').trans hs
  let P := ∏ a ∈ u, a
  have hP : 0 < P := prod_pos fun a ha ↦ by have := (hu a ha).1; omega
  let K := (2 : ℝ) ^ P.primeFactors.card
  have hK : 0 < K := by unfold K; positivity
  let D := 4 * (P : ℝ)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨(C / D ^ b) / K, by positivity, ?_⟩
  have ht : Tendsto (fun X : ℝ ↦ X / D) atTop atTop :=
    tendsto_id.atTop_div_const hD
  filter_upwards [ht.eventually sup, eventually_ge_atTop 0] with X hX hX₀
  have hr := radical_count good sq u hu (X := X) (Y := X / D) hn
    (show D * (X / D) ≤ X by field_simp; exact le_rfl)
  have hle := hX.trans hr
  change C * (X / D) ^ b ≤ K * _ at hle
  rw [Real.div_rpow hX₀ hD.le] at hle
  apply le_of_mul_le_mul_left _ hK
  calc
    _ = C * (X ^ b / D ^ b) := by field_simp
    _ ≤ _ := hle

/-- There are enough roots below (log X)^(1/b). Their product can be bounded
even when the target number of roots is rounded up. -/
theorem small_seeds (good : ℕ → Prop) {b c d : ℝ} (hb : 0 < b)
    (hc : 0 < c) (hcd : c < d) (supply : Supply good b) :
    ∀ᶠ X : ℝ in atTop, ∃ u : Finset ℕ, (∀ n ∈ u, 2 ≤ n ∧ good n) ∧
      c * log X / log (log X) ≤ (u.card : ℝ) ∧ (↑(∏ n ∈ u, n) : ℝ) ≤ X ^ (d / b) := by
  obtain ⟨C, hC, sup⟩ := supply
  have hsmall : ∀ᶠ X : ℝ in atTop, log (log X) ≤ (d - c) * log X := by
    filter_upwards [tendsto_log_atTop.eventually
      (Real.isLittleO_log_id_atTop.def (sub_pos.mpr hcd)),
      tendsto_log_atTop.eventually (eventually_ge_atTop 0)] with X h hX
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg hX] using h)
  filter_upwards [hsmall, tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop (d / C)),
    ((tendsto_rpow_atTop (inv_pos.mpr hb)).comp tendsto_log_atTop).eventually sup,
    eventually_gt_atTop 0] with X hsmall hX hC' hsup hX₀
  have hl : 0 < log X := lt_trans zero_lt_one hX
  have hll : 0 < log (log X) := log_pos hX
  let Y := log X ^ b⁻¹
  have hY : 0 < Y := by unfold Y; positivity
  change C * (log X ^ b⁻¹) ^ b ≤ ((rootsUpTo good Y).card : ℝ) at hsup
  rw [rpow_inv_rpow hl.le hb.ne'] at hsup
  let h := ⌈c * log X / log (log X)⌉₊
  have hbound : (h : ℝ) * log (log X) ≤ d * log X := by
    have hh : (h : ℝ) < c * log X / log (log X) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hh' := mul_lt_mul_of_pos_right hh hll
    rw [add_mul, div_mul_cancel₀ _ hll.ne', one_mul] at hh'
    linarith
  have hcard : h ≤ (rootsUpTo good Y).card := by
    have hd := (div_le_iff₀ hC).mp (show d / C ≤ log (log X) from hC')
    have hle : (h : ℝ) ≤ C * log X := by
      apply le_of_mul_le_mul_right _ hll
      exact hbound.trans (by convert mul_le_mul_of_nonneg_right hd hl.le using 1; ring)
    exact_mod_cast hle.trans hsup
  obtain ⟨u, hu, hsize⟩ := exists_subset_card_eq hcard
  refine ⟨u, fun n hn ↦ ⟨(roots_mem (hu hn)).1, (roots_mem (hu hn)).2.1⟩,
    by rw [hsize]; exact Nat.le_ceil _, ?_⟩
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ _n ∈ u, Y := prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
      (fun n hn ↦ (roots_mem (hu hn)).2.2)
    _ = Y ^ h := by rw [prod_const, hsize]
    _ ≤ X ^ (d / b) := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_pow, log_rpow hX₀]
      unfold Y
      rw [log_rpow hl]
      convert mul_le_mul_of_nonneg_right hbound (inv_nonneg.mpr hb.le) using 1 <;> ring


/-- Power saving absorbs an arbitrary fixed factor. -/
theorem absorb {a b D : ℝ} (h : a < b) (C : ℝ) (hD : 0 < D) :
    ∀ᶠ X : ℝ in atTop, C * X ^ a ≤ D * X ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually
    (eventually_ge_atTop (C / D)), eventually_gt_atTop 0] with X hX hx
  have hh := (div_le_iff₀' hD).mp (show C / D ≤ X ^ (b - a) from hX)
  convert mul_le_mul_of_nonneg_right hh (rpow_pos_of_pos hx a).le using 1
  rw [mul_assoc, ← rpow_add hx, sub_add_cancel]

/-- For every exponent strictly below b - c the lower bound holds with
constant 1 for all sufficiently large real cutoffs. -/
theorem many_growing (good : ℕ → Prop) (sq : ∀ n, good n → Squarefree n)
    {b c r : ℝ} (hc : 0 < c) (hcb : c < b) (supply : Supply good b)
    (hr : r < b - c) :
    ∀ᶠ X : ℝ in atTop, X ^ r ≤
      ((radicands good (c * log X / log (log X)) X).card : ℝ) := by
  have hb := lt_trans hc hcb
  obtain ⟨e, hce, he⟩ := exists_between (lt_min hcb (show c < b - r by linarith))
  have heb := (lt_min_iff.mp he).1
  have her := (lt_min_iff.mp he).2
  obtain ⟨d, hcd, hde⟩ := exists_between hce
  let v := (b - e) / b
  have hv : 0 < v := div_pos (sub_pos.mpr heb) hb
  have hvs : d / b + v < 1 := by
    unfold v
    rw [← add_div, div_lt_iff₀ hb]
    linarith
  have hvb : v * b = b - e := div_mul_cancel₀ _ hb.ne'
  have hdb : d / b < 1 := by linarith
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (show 0 < v * b - r by linarith)
  obtain ⟨D, hD, hD'⟩ := labels_small hδ
  have hu := small_seeds good hb hc hcd supply
  obtain ⟨C, hC, sup⟩ := supply
  filter_upwards [hu, absorb hvs 4 zero_lt_one, (tendsto_rpow_atTop hv).eventually sup,
    absorb (show δ + r < v * b by linarith) D hC, eventually_ge_atTop 1] with
      X hseeds hout hs hin hX
  have hx := lt_of_lt_of_le zero_lt_one hX
  obtain ⟨u, hu, hcard, hP⟩ := hseeds
  let P := ∏ n ∈ u, n
  have hp : 0 < P := prod_pos fun a ha ↦ by have := (hu a ha).1; omega
  have hPX : (P : ℝ) ≤ X := hP.trans ((rpow_le_rpow_of_exponent_le hX hdb.le).trans
    (rpow_one X).le)
  have hsize : 4 * (P : ℝ) * X ^ v ≤ X := by
    rw [rpow_one, one_mul, rpow_add hx, ← mul_assoc] at hout
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hP (by norm_num)) (by positivity)) hout
  have hm : (2 : ℝ) ^ P.primeFactors.card ≤ D * X ^ δ :=
    (hD' P hp).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (Nat.cast_nonneg P) hPX hδ.le) hD.le)
  have ht := radical_count good sq u hu hcard hsize
  apply le_of_mul_le_mul_left _ (show 0 < D * X ^ δ by positivity)
  rw [rpow_add hx, ← mul_assoc] at hin
  change C * (X ^ v) ^ b ≤ _ at hs
  rw [← rpow_mul hx.le] at hs
  exact hin.trans (hs.trans (ht.trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))))

/-- A supply with arbitrarily small losses in the exponent is enough.
In particular this covers the combined construction at b = 55/94. -/
theorem many_growing_of_losses (good : ℕ → Prop) (sq : ∀ n, good n → Squarefree n)
    {b c r : ℝ} (hc : 0 < c) (hcb : c < b)
    (supply : ∀ ε : ℝ, 0 < ε → ε < b → Supply good (b - ε)) (hr : r < b - c) :
    ∀ᶠ X : ℝ in atTop, X ^ r ≤
      ((radicands good (c * log X / log (log X)) X).card : ℝ) := by
  obtain ⟨ε, hε, he⟩ := exists_between
    (lt_min (sub_pos.mpr hcb) (sub_pos.mpr hr))
  obtain ⟨he₁, he₂⟩ := lt_min_iff.mp he
  exact many_growing good sq hc (by linarith : c < b - ε)
    (supply ε hε (by linarith)) (by linarith)

end BeyondBox.FieldProducts
