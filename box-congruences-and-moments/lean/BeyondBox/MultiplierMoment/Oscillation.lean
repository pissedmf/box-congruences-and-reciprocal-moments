module

public import BeyondBox.MultiplierMoment.Polynomial

/-!
# Variation of a discrete Fourier series on arbitrary disjoint mesh intervals
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment


open BeyondBox.Pairs.Targets

variable {U t H : ℕ} [NeZero U] {B : ℝ} {s : Finset ℕ} {A : ℕ → Finset ℤ}

def shell (U t : ℕ) := (Ico 1 U).filter fun k => Nat.log 2 (short U k) = t

theorem in_shell {U k : ℕ} (hk : k ∈ shell U t) :
    k ∈ Ico 1 U ∧ 2 ^ t ≤ short U k ∧ short U k < 2 ^ t * 2 := by
  obtain ⟨hk, he⟩ := mem_filter.mp hk
  rw [← he, ← pow_succ]
  exact ⟨hk, Nat.pow_log_le_self 2 (short_pos hk).ne', Nat.lt_pow_succ_log_self (by decide) _⟩

theorem shell_card (U t : ℕ) :
    ((shell U t).card : ℝ) ≤ 4 * (2 : ℝ) ^ t := by
  let code k := (short U k, decide (k ≤ U - k))
  have hc : (shell U t).card ≤ (range (2 ^ t * 2) ×ˢ (univ : Finset Bool)).card := by
    refine card_le_card_of_injOn code (fun k hk => mem_product.mpr
      ⟨mem_range.mpr (in_shell hk).2.2, mem_univ _⟩) ?_
    intro k hk l hl he
    exact short_recover (in_shell hk).1 (in_shell hl).1 (congrArg Prod.fst he) (congrArg Prod.snd he)
  refine (Nat.cast_le.mpr hc).trans_eq ?_
  rw [card_product, card_range, card_univ, Fintype.card_bool]
  push_cast
  ring

def primitiveCoeff (U : ℕ) [NeZero U] (v : ℕ → ℂ) (k : ℕ) := v k / (char (k : ZMod U) - 1)

theorem primitiveCoeff_bound {k : ℕ} (hk : k ∈ shell U t) {v : ℕ → ℂ} (hv : ‖v k‖ ≤ B) :
    ‖primitiveCoeff U v k‖ ≤ B * U / (2 : ℝ)^t ∧ step U (primitiveCoeff U v) k = v k := by
  have hp := NeZero.pos U
  have hh : (2 : ℝ) ^ t / U ≤ ‖char (k : ZMod U) - 1‖ := by
    refine le_trans ?_ (frequency_chord (in_shell hk).1)
    exact div_le_div_of_nonneg_right (by exact_mod_cast (in_shell hk).2.1) (Nat.cast_nonneg _)
  have he : 0 < ‖char (k : ZMod U) - 1‖ := lt_of_lt_of_le (by positivity) hh
  rw [step, primitiveCoeff, norm_div, mul_div_cancel₀ _ (norm_pos_iff.mp he)]
  constructor
  · refine (div_le_div_of_nonneg_right hv he.le).trans ?_
    refine (div_le_div_of_nonneg_left ((norm_nonneg _).trans hv) (by positivity) hh).trans_eq ?_
    rw [div_div_eq_mul_div]
  rfl

def blockSignal (U : ℕ) [NeZero U] (S : Finset ℕ) (v : ℕ → ℂ) (I : Finset ℤ) :=
  ∑ z ∈ I, poly U S v (z.toNat - 1)

theorem shell_bound (ha : Family U s A) (t : ℕ) {v : ℕ → ℂ} (_hB : 0 ≤ B)
    (hv : ∀ k ∈ range U, ‖v k‖ ≤ B) :
    ∑ i ∈ s, ‖blockSignal U (shell U t) v (A i)‖ ^ 2 ≤
      64 * (U : ℝ)^2 * B ^ 2 := by
  let w := primitiveCoeff U v
  have hs : shell U t ⊆ range U :=
    fun _ hk => mem_range.mpr (mem_Ico.mp (in_shell hk).1).2
  have he (k) (hk : k ∈ shell U t) : step U w k = v k :=
    (primitiveCoeff_bound hk (hv k (hs hk))).2
  have hi (i) (h : i ∈ s) :
      blockSignal U (shell U t) v (A i) = increment (poly U (shell U t) w) (A i) := by
    refine sum_congr rfl fun z hz => ?_
    rw [delta_poly U _ _ (ha.inside i h hz)]
    exact sum_congr rfl fun k hk => by rw [he k hk]
  have hb : (∑ k ∈ shell U t, ‖w k‖^2) ≤
      4 * (2 : ℝ)^t * (B * U / (2 : ℝ)^t)^2 := by
    refine (sum_le_sum (fun k hk => pow_le_pow_left₀ (norm_nonneg _)
      (primitiveCoeff_bound hk (hv k (hs hk))).1 2)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (shell_card _ _) (sq_nonneg _)
  have hc : (∑ k ∈ shell U t, ‖step U w k‖^2) ≤ 4 * (2 : ℝ)^t * B ^ 2 := by
    refine (sum_le_sum (g := fun _ => B ^ 2) fun k hk => ?_).trans ?_
    · rw [he k hk]
      exact pow_le_pow_left₀ (norm_nonneg _) (hv k (hs hk)) _
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (shell_card _ _) (sq_nonneg _)
  have hE : BandEnergy U (poly U (shell U t) w) (fun _ => 1) ≤ (4 * U * B)^4 := by
    simp only [BandEnergy, mul_one, div_one, delta_energy hs]
    refine (mul_le_mul ((amplitude_energy hs w).trans
      (mul_le_mul_of_nonneg_left hb (by positivity)))
      (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) (by positivity) (by positivity)).trans ?_
    have hu := NeZero.pos U
    field_simp
    nlinarith [show 0 ≤ (U : ℝ)^4 * B^4 by positivity]
  rw [sum_congr rfl (fun i h => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hi i h))]
  exact (variation_band ha _ (fun _ _ => zero_lt_one) hE).trans_eq (by ring)

theorem constant_bound (ha : Family U s A) {v : ℕ → ℂ} (hv : ‖v 0‖ ≤ B) :
    ∑ i ∈ s, ‖blockSignal U {0} v (A i)‖^2 ≤ (U : ℝ)^2 * B ^ 2 := by
  have hB := (norm_nonneg _).trans hv
  have h1 (i) (hi : i ∈ s) : ((A i).card : ℝ) ≤ U :=
    Nat.cast_le.mpr ((card_le_card (ha.inside i hi)).trans_eq (card_initial _))
  have hh (i) (hi : i ∈ s) : ‖blockSignal U {0} v (A i)‖^2 ≤
      (A i).card * ((U : ℝ) * B ^ 2) := by
    simp only [blockSignal, poly, sum_singleton, tone, Nat.cast_zero, zero_mul, at_zero,
      one_mul, sum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast, mul_pow]
    rw [sq ((A i).card : ℝ), mul_assoc]
    gcongr
    exact Nat.cast_le.mp (h1 i hi)
  refine (sum_le_sum hh).trans ?_
  rw [← sum_mul, ← Nat.cast_sum, sq (U : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha.total) (by positivity)


theorem signal_partition (hU : U < 2 ^ H) (v : ℕ → ℂ) (I : Finset ℤ) :
    blockSignal U (range U) v I =
      blockSignal U {0} v I + ∑ t ∈ range H, blockSignal U (shell U t) v I := by
  have hu := NeZero.pos U
  have hm (k) (hk : k ∈ Ico 1 U) : Nat.log 2 (short U k) ∈ range H :=
    mem_range.mpr (Nat.log_lt_of_lt_pow (short_pos hk).ne' ((short_lt hk).trans hU))
  unfold blockSignal
  rw [sum_comm (s := range H), ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  unfold poly shell
  rw [sum_fiberwise_of_maps_to hm, ← sum_range_add_sum_Ico _ hu, sum_range_one, sum_singleton]

/-- Plancherel on logarithmic shells bounds the interval variation by the
uniform norm of the finite Fourier transform, with only a logarithmic loss. -/
theorem signal_bound (ha : Family U s A) (hU : U < 2 ^ H) {v : ℕ → ℂ} (hB : 0 ≤ B)
    (hv : ∀ k ∈ range U, ‖v k‖ ≤ B) :
    ∑ i ∈ s, ‖blockSignal U (range U) v (A i)‖ ^ 2 ≤
      128 * ((H : ℝ) + 1)^2 * (U : ℝ) ^ 2 * B ^ 2 := by
  let g (i t : ℕ) := blockSignal U (shell U t) v (A i)
  let c (i : ℕ) := blockSignal U {0} v (A i)
  have he (i : ℕ) : ‖blockSignal U (range U) v (A i)‖^2 ≤
      2 * ‖c i‖^2 + (2 * H) * ∑ t ∈ range H, ‖g i t‖^2 := by
    have hh := cs_norm (range H) (g i)
    rw [card_range] at hh
    rw [signal_partition hU]
    change ‖c i + ∑ t ∈ range H, g i t‖^2 ≤ _
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (c i) (∑ t ∈ range H, g i t)) 2
    nlinarith [sq_nonneg (‖c i‖ - ‖∑ t ∈ range H, g i t‖)]
  refine (sum_le_sum (fun i _ => he i)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
  have hh := sum_le_sum (s := range H) fun t _ => shell_bound ha t hB hv
  rw [sum_const, card_range, nsmul_eq_mul] at hh
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (constant_bound ha (hv 0 (mem_range.mpr (NeZero.pos _)))) (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * (H : ℝ)))).trans ?_
  linarith [show 0 ≤ (H : ℝ) * (U : ℝ)^2 * B^2 by positivity,
    show 0 ≤ (U : ℝ)^2 * B^2 by positivity]

end BeyondBox.MultiplierMoment
