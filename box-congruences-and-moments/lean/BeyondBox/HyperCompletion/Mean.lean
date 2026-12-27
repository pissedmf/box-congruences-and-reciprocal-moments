module

public import BeyondBox.HyperCompletion.Base

/-!
# Exact translation mean and finite bias at composite moduli
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Pairs.Size BeyondBox.Pairs.Targets
open scoped Classical

namespace BeyondBox.HyperCompletion

open BeyondBox.Pairs.Hyperbola

variable {q : ℕ} [NeZero q] {a : ℤ}

theorem sum_residues {M : Type*} [AddCommMonoid M] (f : ZMod q → M) :
    (∑ x : ZMod q, f x) = ∑ u ∈ range q, f (u : ZMod q) := by
  refine sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr x.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective _ h) ?_
    (fun x _ => by rw [ZMod.natCast_zmod_val])
  exact fun u hu => ⟨u, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hu)⟩

theorem sum_segment {M : Type*} [AddCommMonoid M] (f : ZMod q → M) :
    (∑ x : ZMod q, f x) = ∑ u ∈ segmentN q, f (u : ZMod q) := by
  calc
    _ = ∑ x : ZMod q, f (1+x) :=
      (Fintype.sum_equiv (Equiv.addLeft 1) (fun x => f (1+x)) f (fun _ => rfl)).symm
    _ = _ := by
      rw [sum_residues, segmentN, ← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
      simp only [Order.succ_eq_add_one, add_tsub_cancel_right, Nat.cast_add, Nat.cast_one]

/-- The exact main coefficient, allowing a nonunit target r. -/
def bias (q r : ℕ) : ℝ :=
  ∑ g ∈ q.divisors, if g ∣ r then ((q/g).totient : ℝ) / (q/g : ℕ) else 0

theorem bias_eq (r : ℕ) :
    bias q r = ∑ g ∈ (Nat.gcd r q).divisors, ((q/g).totient : ℝ) / (q/g : ℕ) := by
  have h : q.divisors.filter (fun g => g ∣ r) = (Nat.gcd r q).divisors := by
    ext g
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, NeZero.ne q,
      (Nat.gcd_pos_of_pos_right r (NeZero.pos q)).ne', and_comm]
  rw [bias, ← sum_filter, h]

theorem complete_pairs (ha : IsCoprime a (q : ℤ)) (r : ℕ) :
    (∑ x : ZMod q, ∑ y : ZMod q,
      if (a : ZMod q)*x*y = (r : ZMod q) then (1 : ℝ) else 0) = (q : ℝ) * bias q r := by
  have step (u : ℕ) :
      (∑ y : ZMod q, if (a : ZMod q) * (u : ZMod q) * y = (r : ZMod q) then (1 : ℝ) else 0) =
        if q.gcd u ∣ r then (q.gcd u : ℝ) else 0 := by
    rw [sum_segment]
    have eq (v : ℕ) : (a : ZMod q)*(u : ZMod q)*(v : ZMod q) = (r : ZMod q) ↔
        BeyondBox.Pairs.Hyperbola.congr a (r : ℤ) q (u,v) := by
      rw [BeyondBox.Pairs.Hyperbola.congr, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_eq_zero]
    simp only [eq, sum_boole, complete_row (NeZero.pos q) ha, Int.natCast_dvd_natCast,
      Nat.cast_ite, Nat.cast_zero]
  rw [sum_residues]
  simp only [step]
  have hm : ∀ u ∈ range q, Nat.gcd q u ∈ q.divisors :=
    fun u _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q u, NeZero.ne q⟩
  rw [← sum_fiberwise_of_maps_to hm, bias, mul_sum]
  refine sum_congr rfl fun g hg => ?_
  have hd := Nat.dvd_of_mem_divisors hg
  have hp := Nat.pos_of_mem_divisors hg
  rw [sum_congr rfl (g := fun _ => if g ∣ r then (g : ℝ) else 0)
      (fun u hu => by rw [(mem_filter.mp hu).2]), sum_const,
      ← Nat.totient_div_of_dvd hd, nsmul_eq_mul]
  split
  · rw [Nat.cast_div_charZero hd]
    have hq : (q : ℝ) ≠ 0 := NeZero.ne _
    field_simp
  simp

theorem mean_exact (ha : IsCoprime a (q : ℤ)) (H K : ℕ) :
    (∑ x : ZMod q, ∑ y : ZMod q, avg a H K x y) / (q : ℝ)^2 =
      ((H : ℝ)^2 / q) / K * ∑ r ∈ segmentN K, bias q r := by
  have tr (r u v : ℕ) :
      (∑ x : ZMod q, ∑ y : ZMod q,
        if (a : ZMod q)*(x+(u : ZMod q))*(y+(v : ZMod q)) = (r : ZMod q) then (1 : ℝ) else 0) =
          (q : ℝ) * bias q r := by
    rw [← complete_pairs ha]
    refine Fintype.sum_equiv (Equiv.addRight (u : ZMod q)) _ _ fun x => ?_
    exact Fintype.sum_equiv (Equiv.addRight (v : ZMod q)) _ _ fun y => rfl
  simp only [avg, ← sum_div]
  simp_rw [sum_comm (s := (univ : Finset (ZMod q))) (t := segmentN K),
    sum_comm (s := (univ : Finset (ZMod q))) (t := segmentN H)]
  simp only [tr, sum_const, segment_card, nsmul_eq_mul, ← mul_sum]
  by_cases hK : K = 0
  · simp [hK]
  field_simp

omit [NeZero q] in
theorem sum_bias (K : ℕ) :
    (∑ r ∈ segmentN K, bias q r) =
      ∑ g ∈ q.divisors, ((K/g : ℕ) : ℝ) * (((q/g).totient : ℝ) / (q/g : ℕ)) := by
  unfold bias
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← multiple_count K g]
  rfl

theorem bias_normalization (K : ℕ) :
    (∑ g ∈ q.divisors, ((K : ℝ)/g) * (((q/g).totient : ℝ) / (q/g : ℕ))) = K := by
  calc
    _ = ((K : ℝ)/q) * ∑ g ∈ q.divisors, ((q/g).totient : ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun g hg => ?_
      have hp := Nat.pos_of_mem_divisors hg
      rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hg)]
      field_simp
    _ = _ := by
      rw [← Nat.cast_sum, Nat.sum_div_divisors q Nat.totient, Nat.sum_totient]
      exact div_mul_cancel₀ _ (NeZero.ne (q : ℝ))

theorem sum_bias_error (K : ℕ) :
    |(∑ r ∈ segmentN K, bias q r) - K| ≤ (q.divisors.card : ℝ) := by
  rw [sum_bias]
  conv_lhs => arg 1; rhs; rw [← bias_normalization (q := q)]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum (g := fun _ => (1 : ℝ)) fun g hg => ?_) (by simp)
  have hp := Nat.pos_of_mem_divisors hg
  have h1 : |((K/g : ℕ) : ℝ) - (K : ℝ) / g| ≤ 1 := by
    rw [← multiple_count]
    exact discrepancy hp K
  have h2 : ((q/g).totient : ℝ) / (q/g : ℕ) ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.totient_le _)) (by positivity)
  rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((q/g).totient : ℝ) / (q/g : ℕ))]
  exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul _)

theorem mean_bound (ha : IsCoprime a (q : ℤ)) (H : ℕ) {K : ℕ} (hK : 0 < K) :
    |(∑ x : ZMod q, ∑ y : ZMod q, avg a H K x y) / (q : ℝ)^2 - (H : ℝ)^2 / q| ≤
      ((H : ℝ)^2 / q) / K * q.divisors.card := by
  rw [mean_exact ha]
  have h := sum_bias_error (q := q) K
  have he : (H : ℝ)^2 / q / K * (∑ r ∈ segmentN K, bias q r) - (H : ℝ)^2 / q =
      (H : ℝ)^2 / q / K * ((∑ r ∈ segmentN K, bias q r) - K) := by
    rw [mul_sub, div_mul_cancel₀ _ (by positivity)]
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (H : ℝ)^2 / q / K)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end BeyondBox.HyperCompletion
