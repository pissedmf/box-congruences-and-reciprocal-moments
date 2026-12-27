module

public import BeyondBox.FieldProducts.Scales

/-!
# A lower bound from varying heights independently
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.FieldProducts

private theorem floor_step {x T d : ℝ} (hd : 0 < d) (hx : T ≤ x) :
    ∃ L : ℕ, T + L * d ≤ x ∧ x ≤ T + (L + 1) * d ∧ x ≤ (L + 1) * (|T| + d) := by
  let L := ⌊(x - T) / d⌋₊
  have hu : x - T < ((L : ℝ) + 1) * d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hl : (L : ℝ) * d ≤ x - T := (le_div_iff₀ hd).mp (Nat.floor_le
    (div_nonneg (sub_nonneg.mpr hx) hd.le))
  refine ⟨L, by linarith, by linarith, ?_⟩
  nlinarith [le_abs_self T, mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (abs_nonneg T)]

/-- A full range of discriminant cutoffs, with a constant-factor loss from rounding. -/
theorem scale_cutoff {k : ℕ} (hk : 0 < k) (a₀ : ℕ) {B D p q : ℝ}
    (hB : 1 < B) (hD : 0 < D) (hp : 0 < p) (hq : 0 < q) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧ ∀ᶠ X : ℝ in atTop, ∃ L : ℕ,
      D * (B ^ (k * (a₀ + L))) ^ q ≤ X ∧
      X ^ (p / q) ≤ U * (B ^ (k * (a₀ + L))) ^ p ∧
      log X ≤ (L + 1) * V := by
  let d := (k : ℝ) * q * log B
  let T := log D + a₀ * d
  have hB₀ : 0 < B := lt_trans zero_lt_one hB
  have hd : 0 < d := mul_pos (mul_pos (by exact_mod_cast hk) hq) (log_pos hB)
  refine ⟨exp ((log D + d) * (p / q)), |T| + d, exp_pos _, by positivity, ?_⟩
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop T),
    eventually_gt_atTop 0] with X hx hX
  obtain ⟨L, hl, hu, ht⟩ := floor_step hd hx
  refine ⟨L, ?_, ?_, ht⟩
  · apply (log_le_log_iff (by positivity) hX).mp
    rw [log_mul hD.ne' (by positivity), log_rpow (by positivity), log_pow]
    push_cast
    unfold T d at hl
    linarith
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (exp_pos _).ne' (by positivity), log_exp, log_rpow hX,
      log_rpow (by positivity), log_pow]
    push_cast
    calc
      _ ≤ (p / q) * (T + (L + 1) * d) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by unfold T d; field_simp; ring

/-- Count a finite sample via a field map when each unmarked field has only
boundedly many labels and a labelled field recovers the sample. -/
theorem count_by_labels {α β γ : Type*} [Fintype γ]
    (s : Finset α) (fields : Finset β) (f : α → β) (label : α → γ)
    (hmem : ∀ x ∈ s, f x ∈ fields)
    (recover : ∀ x ∈ s, ∀ y ∈ s, f x = f y → label x = label y → x = y) :
    (s.card : ℝ) ≤ Fintype.card γ * (fields.card : ℝ) := by
  have h : s.card ≤ (univ ×ˢ fields : Finset (γ × β)).card := by
    apply card_le_card_of_injOn (fun x ↦ (label x, f x))
    · exact fun x hx ↦ mem_product.mpr ⟨mem_univ _, hmem x hx⟩
    · exact fun x hx y hy hxy ↦ recover x hx y hy
        (congrArg Prod.snd hxy) (congrArg Prod.fst hxy)
  rw [card_product, card_univ] at h
  exact_mod_cast h

variable {J : Type*} [Fintype J] [Nonempty J] {A : J → Type*}

/-- A lower bound for the unmarked objects. The input `count` only counts images
of finite sets of admissible tuples under an at most `M`-to-one construction. -/
theorem dyadic_lower (s : ∀ j, ℕ → Finset (A j)) (N : ℝ → ℝ)
    {a₀ : ℕ} {B C D M p q : ℝ}
    (hB : 1 < B) (hC : 0 < C) (hD : 0 < D) (hM : 0 < M) (hp : 0 < p) (hq : 0 < q)
    (size : ∀ j a, a₀ ≤ a → C * (B ^ a) ^ p ≤ ((s j a).card : ℝ))
    (sep : ∀ j a b, a₀ ≤ a → a₀ ≤ b → a ≠ b → Disjoint (s j a) (s j b))
    (count : ∀ (X : ℝ) (t : Finset (∀ j, A j)), (∀ x ∈ t, ∃ a : J → ℕ,
      (∀ j, a₀ ≤ a j ∧ x j ∈ s j (a j)) ∧ D * (B ^ (∑ j, a j)) ^ q ≤ X) →
      (t.card : ℝ) ≤ M * N X) :
    ∃ c > (0 : ℝ), ∀ᶠ X : ℝ in atTop,
      c * X ^ (p / q) * (log X) ^ (Fintype.card J - 1) ≤ N X := by
  let k := Fintype.card J
  have hB₀ : 0 < B := lt_trans zero_lt_one hB
  obtain ⟨U, V, hU, hV, cutoff⟩ := scale_cutoff (k := k) Fintype.card_pos a₀ hB hD hp hq
  let c := C ^ k / (U * V ^ (k - 1) * M)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [cutoff, eventually_ge_atTop 1] with X hX hx
  obtain ⟨L, hDL, hU' , hV'⟩ := hX
  obtain ⟨t, ht₁, ht₂⟩ := scale_tuples s hB₀ hC size sep L
  have hcount : (t.card : ℝ) ≤ M * N X := by
    refine count _ t fun x hxt ↦ ?_
    obtain ⟨a, ha, ha'⟩ := ht₂ x hxt
    exact ⟨a, ha, by rw [ha']; exact hDL⟩
  apply le_of_mul_le_mul_left _ hM
  have hX₀ : 0 < X := lt_of_lt_of_le zero_lt_one hx
  calc
    _ ≤ M * (c * (U * (B ^ (k * (a₀ + L))) ^ p) * ((L + 1) * V : ℝ) ^ (k - 1)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hU' hc.le)
          (pow_le_pow_left₀ (log_nonneg hx) hV' (k - 1))
          (pow_nonneg (log_nonneg hx) _) (by positivity)) hM.le
    _ = (↑L + 1 : ℝ) ^ (k - 1) * (C ^ k * (B ^ (k * (a₀ + L))) ^ p) := by
      unfold c
      rw [mul_pow]
      have hv := pow_pos hV (k - 1)
      field_simp
    _ ≤ _ := ht₁.trans hcount

end BeyondBox.FieldProducts
