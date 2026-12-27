module

public import BeyondBox.HyperCompletion.Progression
public import BeyondBox.HyperCompletion.Expand

/-!
# The product kernel on the coordinate axes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Size (segmentN multiple_count)
open Pairs.Targets (progression progression_zero char)
open Pairs.Hyperbola (mu mu_le mu_sum)
open HyperCompletion

variable {Q m d K : ℕ} [NeZero Q] [NeZero m]

theorem all_progressions (Q : ℕ) [NeZero Q] (K : ℕ) :
    (∑ b : ZMod Q, progression (-b) K) = (K/Q : ℕ) * (Q:ℂ) := by
  unfold progression
  rw [sum_comm]
  have h (r : ℕ) :
      (∑ b : ZMod Q, char (-b * (r:ZMod Q))) = if Q ∣ r then (Q:ℂ) else 0 := by
    simp_rw [show ∀ b : ZMod Q, -b * (r:ZMod Q) = -(r:ZMod Q)*b from fun b => by ring]
    simp only [orthogonal, neg_eq_zero, ZMod.natCast_eq_zero_iff]
  rw [sum_congr rfl (fun r _ => h r), ← sum_filter, sum_const, nsmul_eq_mul]
  rw [← multiple_count]
  rfl

theorem progression_expand (h : Q ∣ m) (x : ZMod Q) (K : ℕ) :
    progression (-(expand h x)) K = progression (-x) K := by
  refine sum_congr rfl fun r _ => ?_
  rw [neg_mul, neg_mul, char_neg, char_neg, char_expand_mul, map_natCast]

theorem multiples_progression (hd : d ∣ Q) (K : ℕ) :
    ‖∑ b : ZMod Q with d ∣ b.val, progression (-b) K‖ ≤ (K:ℝ) := by
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos _)).ne'⟩
  have : NeZero (Q/d) := ⟨(index_pos hd).ne'⟩
  let h := Nat.div_dvd_of_dvd hd
  have hsum :
      (∑ b : ZMod Q with d ∣ b.val, progression (-b) K) =
      ∑ x : ZMod (Q/d), progression (-x) K := by
    symm
    refine sum_bij (fun x _ => expand h x) ?_ ?_ ?_ ?_
    · intro x _
      simp only [mem_filter, mem_univ, true_and, val_expand, complement hd, dvd_mul_right]
    · exact fun _ _ _ _ e => expand_injective h e
    · intro b hb
      obtain ⟨x, hx⟩ := (expand_image h b).mpr (by rw [complement hd]; exact (mem_filter.mp hb).2)
      exact ⟨x, mem_univ _, hx⟩
    · exact fun x _ => (progression_expand h x K).symm
  rw [hsum, all_progressions, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  exact_mod_cast Nat.div_mul_le_self K (Q/d)

theorem zmod_units_sum (f : ZMod Q → ℂ) :
    (∑ b : (ZMod Q)ˣ, f b) = ∑ b : ZMod Q with b.val.Coprime Q, f b := by
  refine sum_bij (fun b _ => (b:ZMod Q)) ?_ ?_ ?_ ?_
  · exact fun b _ => mem_filter.mpr ⟨mem_univ _, ZMod.val_coe_unit_coprime b⟩
  · exact fun _ _ _ _ e => Units.ext e
  · intro b hb
    exact ⟨ZMod.unitOfCoprime b.val (mem_filter.mp hb).2, mem_univ _, ZMod.natCast_zmod_val b⟩
  · exact fun _ _ => rfl

theorem unit_expansion (f : ZMod Q → ℂ) :
    (∑ b : (ZMod Q)ˣ, f b) = ∑ d ∈ Q.divisors, (mu d : ℂ) * ∑ b : ZMod Q with d ∣ b.val, f b := by
  rw [zmod_units_sum, sum_filter]
  simp only [mul_sum, sum_filter, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_filter, ← sum_mul]
  have hf : Q.divisors.filter (· ∣ b.val) = (Nat.gcd b.val Q).divisors := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, (Nat.gcd_pos_of_pos_right b.val (NeZero.pos Q)).ne',
      NeZero.ne Q, and_comm]
  rw [hf, ← Complex.ofReal_sum, mu_sum]
  by_cases hc : b.val.Coprime Q
  · simp [hc]
  · simp [hc]

theorem unit_progression_le (K : ℕ) :
    ‖∑ b : (ZMod Q)ˣ, progression (-(b:ZMod Q)) K‖ ≤ (Q.divisors.card:ℝ)*K := by
  rw [unit_expansion (fun b : ZMod Q => progression (-b) K)]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul (mu_le d) (multiples_progression (Nat.dvd_of_mem_divisors hd) K)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem C_zero (a : ℤ) (K : ℕ) :
    C a K (0:ZMod Q) =
      (∑ b : (ZMod Q)ˣ, progression (-(b:ZMod Q)) K) / (K:ℂ) := by
  simp only [C, F, mul_zero, zero_mul, neg_zero, Pairs.Targets.at_zero, mul_one, sum_div]

theorem C_zero_bound (hQ : 1 < Q) (a : ℤ) (hK : 0 < K) :
    ‖C a K (0:ZMod Q)‖ ≤ (Q.divisors.card:ℝ) * min 1 ((Q:ℝ)/K) := by
  have : Fact (1 < Q) := ⟨hQ⟩
  have hp : (0:ℝ) < K := by exact_mod_cast hK
  rw [C_zero, norm_div, Complex.norm_natCast, mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · rw [mul_one, div_le_iff₀ hp]
    exact unit_progression_le K
  have he (b : (ZMod Q)ˣ) : progression (-(b:ZMod Q)) K =
      progression (-(b:ZMod Q)) (K%Q) := progression_mod (neg_ne_zero.mpr b.ne_zero) _
  simp_rw [he]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((unit_progression_le _).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mod_lt _ (NeZero.pos Q)).le) (by positivity)))
      hp.le

theorem C_zero_prime (hp : Nat.Prime Q) (a : ℤ) (hK : 0 < K) (hlt : K < Q) :
    C a K (0:ZMod Q) = -1 := by
  have : Fact Q.Prime := ⟨hp⟩
  have he : (univ.filter (fun b : ZMod Q => b.val.Coprime Q)) = univ.erase 0 := by
    ext b
    simp only [mem_filter, mem_erase, mem_univ, true_and, and_true, ← ZMod.isUnit_iff_coprime,
      ZMod.natCast_zmod_val, isUnit_iff_ne_zero]
  rw [C_zero, zmod_units_sum (fun b : ZMod Q => progression (-b) K), he, sum_erase_eq_sub (mem_univ _), all_progressions,
    Nat.div_eq_of_lt hlt, neg_zero, progression_zero]
  have hk : (K:ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  simp [hk]

end BeyondBox.HyperTranslate
