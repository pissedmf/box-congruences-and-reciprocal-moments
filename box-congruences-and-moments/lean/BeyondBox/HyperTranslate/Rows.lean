module

public import BeyondBox.HyperTranslate.Bias
public import BeyondBox.HyperTranslate.Gain
public import BeyondBox.HyperTranslate.Small

/-!
# Reassembly of all exact-gcd rows with the deterministic bias
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open HyperCompletion

variable {q Q x U H K g : ℕ} {a : ℤ} {L : ℕ → ℝ} {B : ℝ}

theorem group_data (ha : IsCoprime a (q:ℤ)) (hk : K < q)
    (hu : K ≤ U) (hU : U ≤ q) (hh : 0 < H) (hg : g ∈ rowGroups q K) :
    GroupData a q (q/g) U H K g := by
  obtain ⟨hd,hle⟩ := mem_filter.mp hg
  have hdiv := Nat.dvd_of_mem_divisors hd
  have hq := Nat.div_mul_cancel hdiv
  have ht : 1 < q/g := by
    by_contra! h
    have := Nat.mul_le_mul_right g h
    rw [hq,one_mul] at this
    omega
  exact ⟨Nat.pos_of_mem_divisors hd,hle,hq,ht,
    smaller_coprime ha (Nat.div_dvd_of_dvd hdiv),hu,hU,hh⟩

theorem row_identity (hq : 0 < q) (a : ℤ) (x y U H K : ℕ) :
    delta a q U H K x y =
      (∑ g ∈ rowGroups q K, centered a q x y U H K g) - bias q x U H K := by
  simp only [delta, rect_groups hq, sum_div, centered, classAvg, sum_sub_distrib, bias, rowMean]
  ring

theorem row_mean [NeZero q] (ha : IsCoprime a (q:ℤ)) (hk : K < q)
    (hu : K ≤ U) (hU : U ≤ q) (hh : 0 < H) (x : ℕ) :
    (∑ y ∈ range q, rectSum a q U H K x y / K) / q = rowMean q x U H K := by
  have hc (g : ℕ) (hg : g ∈ rowGroups q K) :
      (∑ y ∈ range q, centered a q x y U H K g) = 0 := by
    have d := group_data ha hk hu hU hh hg
    have : NeZero (q/g) := ⟨(zero_lt_one.trans d.lower).ne'⟩
    exact centered_mean d.group_pos d.full d.unit x U H K
  have he (y : ℕ) : rectSum a q U H K x y/K =
      rowMean q x U H K + ∑ g ∈ rowGroups q K, centered a q x y U H K g := by
    have hm := row_identity (NeZero.pos q) a x y U H K
    unfold delta bias at hm
    linarith
  simp_rw [he]
  rw [sum_add_distrib, sum_comm, sum_eq_zero hc, add_zero, sum_const, nsmul_eq_mul, card_range,
    mul_div_cancel_left₀ _ (NeZero.ne (q:ℝ))]

theorem class_energy_bound [NeZero q] [NeZero Q] (d : GroupData a q Q U H K g)
    (hb : 0 ≤ B) (h : ∀ i ∈ levels Q, rowBlock a x U H K g Q (2^i) ≤ B) :
    (∑ y ∈ range q, centered a q x y U H K g ^ 2) ≤
      (q:ℝ) * (envelope budget q * B) := by
  rw [centered_energy d.group_pos d.full d.unit]
  exact mul_le_mul_of_nonneg_left ((common_bound h).trans
    (mul_le_mul_of_nonneg_right (le_envelope budget d.lower.le
      (d.le.trans (Nat.le_self_pow (by decide : 2 ≠ 0) q))) hb)) (by positivity)

theorem sum_centered_sq (S : Finset ℕ) (f : ℕ → ℕ → ℝ) (b : ℝ)
    (h : ∀ g ∈ S, ∑ y ∈ range q, f g y ^ 2 ≤ B) :
    (∑ y ∈ range q, ((∑ g ∈ S, f g y) - b)^2) ≤
      2 * ((S.card:ℝ)^2 * B + (q:ℝ)*b^2) := by
  calc
    _ ≤ ∑ y ∈ range q, 2*((S.card:ℝ)*(∑ g ∈ S, f g y ^ 2) + b^2) := by
      refine sum_le_sum fun y _ => ?_
      have hc := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun g => f g y)
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
      linarith only [hc, sq_nonneg ((∑ g ∈ S, f g y) + b)]
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_comm, sum_const, nsmul_eq_mul, card_range,
        sq (S.card:ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (common_bound h) (by positivity)) le_rfl) (by norm_num)

theorem row_from_blocks [NeZero q] (ha : IsCoprime a (q:ℤ)) (hk : 0 < K) (hkq : K < q)
    (hu : K ≤ U) (hU : U ≤ q) (hh : 0 < H) (hb : 0 ≤ B)
    (h : ∀ g ∈ rowGroups q K, ∀ [NeZero (q/g)], ∀ i ∈ levels (q/g),
      rowBlock a x U H K g (q/g) (2^i) ≤ B) :
    row a q U H K x / q ≤
      2*(q.divisors.card:ℝ)^2*(envelope budget q * B + (mass q U H/K + (H:ℝ)/q)^2) := by
  have hq := NeZero.pos q
  have hs (g : ℕ) (hg : g ∈ rowGroups q K) :
      (∑ y ∈ range q, centered a q x y U H K g ^ 2) ≤
        (q:ℝ) * (envelope budget q * B) := by
    have d := group_data ha hkq hu hU hh hg
    have : NeZero (q/g) := ⟨(zero_lt_one.trans d.lower).ne'⟩
    exact class_energy_bound d hb (h g hg)
  have hc : ((rowGroups q K).card:ℝ) ≤ q.divisors.card := Nat.cast_le.mpr (card_filter_le _ _)
  have hd := subpower_budget.envelope.pos hq
  obtain ⟨hn,hb'⟩ := bias_le hq hk x U H
  rw [row, div_le_iff₀ (by positivity : 0 < (q:ℝ))]
  simp_rw [row_identity hq]
  refine (sum_centered_sq _ (fun g y => centered a q x y U H K g) _ hs).trans ?_
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2)
    (show 0 ≤ (q:ℝ) * (envelope budget q * B) by positivity)
  have hu' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hb' 2) (Nat.cast_nonneg (α:=ℝ) q)
  linarith only [ht,hu']

end BeyondBox.HyperTranslate
