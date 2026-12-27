module

public import BeyondBox.HyperTranslate.Entry
public import BeyondBox.HyperTranslate.Spectral

/-!
# Row means, rounding errors and exact variance within one gcd class
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Size (segmentN)
open Pairs.Targets (char)
open HyperCompletion

variable {a : ℤ} {q Q x U H K g : ℕ}

theorem group_mass (hq : 0 < q) (x U : ℕ) :
    (U:ℝ) = ∑ g ∈ q.divisors, ((unitsIn (q/g) x U g).card:ℝ) := by
  simpa [Nat.card_Ioc] using entries_by_gcd hq x U (fun _ => 1)

theorem group_mean_all (q x U H K : ℕ) :
    (∑ g ∈ rowGroups q K, classMean q x U H K g) =
      ∑ g ∈ q.divisors, classMean q x U H K g := by
  refine sum_subset (filter_subset _ _) ?_
  intro g hg hng
  have hkg : K < g := lt_of_not_ge fun h => hng (mem_filter.mpr ⟨hg,h⟩)
  simp [classMean, Nat.div_eq_of_lt hkg]

def rowMean (q x U H K : ℕ) := ∑ g ∈ rowGroups q K, classMean q x U H K g

def bias (q x U H K : ℕ) := mass q U H - rowMean q x U H K

theorem bias_exact (hq : 0 < q) (hk : 0 < K) (x U H : ℕ) :
    bias q x U H K =
      (H:ℝ)/(K*q) * ∑ g ∈ q.divisors, (unitsIn (q/g) x U g).card * ((K%g:ℕ):ℝ) := by
  rw [bias, rowMean, group_mean_all, mass]
  conv_lhs => lhs; rw [group_mass hq x U, sum_mul, sum_div]
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  have he : ((K%g:ℕ):ℝ) + (g:ℝ) * ((K/g:ℕ):ℝ) = K := by exact_mod_cast Nat.mod_add_div K g
  unfold classMean
  rw [show ((K%g:ℕ):ℝ) = K - (g:ℝ) * ((K/g:ℕ):ℝ) by linarith]
  field_simp

theorem span_round (hg : 0 < g) (x U : ℕ) : span x U g ≤ U/g+1 := by
  have hu := Nat.mod_add_div U g
  have hv := Nat.mod_add_div x g
  have hw := Nat.mod_lt x hg
  have hz := Nat.mod_lt U hg
  rw [span, Nat.sub_le_iff_le_add]
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hg, mul_comm _ g]
  simp only [Nat.succ_eq_add_one, mul_add, mul_one]
  omega

theorem rounding (hg : 0 < g) (q x U K : ℕ) :
    (unitsIn (q/g) x U g).card * (K%g) ≤ U+K := by
  refine (Nat.mul_le_mul_right (K%g)
    ((unitsIn_card _ _ _ _).trans (span_round hg x U))).trans ?_
  rw [add_mul, one_mul]
  exact Nat.add_le_add ((Nat.mul_le_mul_left (U/g) (Nat.mod_lt K hg).le).trans
    (Nat.div_mul_le_self U g)) (Nat.mod_le _ _)

theorem bias_le (hq : 0 < q) (hk : 0 < K) (x U H : ℕ) :
    0 ≤ bias q x U H K ∧
      bias q x U H K ≤ (q.divisors.card:ℝ) * (mass q U H / K + (H:ℝ)/q) := by
  rw [bias_exact hq hk]
  constructor
  · positivity
  have ht (g : ℕ) (hg : g ∈ q.divisors) :
      (unitsIn (q/g) x U g).card * ((K%g:ℕ):ℝ) ≤ (U:ℝ)+K := by
    exact_mod_cast rounding (Nat.pos_of_mem_divisors hg) q x U K
  refine (mul_le_mul_of_nonneg_left (common_bound ht) (by positivity)).trans_eq ?_
  unfold mass
  field_simp

theorem centered_energy [NeZero q] [NeZero Q] (hg : 0 < g) (hfull : Q*g = q)
    (ha : IsCoprime a (Q:ℤ)) (x U H K : ℕ) :
    (∑ y ∈ range q, centered a q x y U H K g ^ 2) =
      (q:ℝ) * ∑ i ∈ levels Q, rowBlock a x U H K g Q (2^i) := by
  let b := fun k : ZMod Q => rowCoeff a x U H K g k
  let F := fun z : ZMod Q => ‖∑ k ∈ univ.erase 0, b k * char (k*z)‖^2
  have hd : Q ∣ q := ⟨g,hfull.symm⟩
  let π := ZMod.castHom hd (ZMod Q)
  have he (y : ℕ) : centered a q x y U H K g ^ 2 = F (π y) := by
    unfold F b π
    rw [map_natCast, ← centered_expansion hg hfull ha,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hQ : (Q:ℝ) ≠ 0 := NeZero.ne _
  simp_rw [he]
  rw [sum_range_zmod (fun z : ZMod q => F (π z)), sum_red_eq hd F,
    show (∑ z, F z) = (Q:ℝ) * ∑ k ∈ univ.erase 0, ‖b k‖^2 from wave_erase_parseval b,
    ← mul_assoc, div_mul_cancel₀ _ hQ, sum_shells]
  rfl

theorem centered_mean [NeZero q] [NeZero Q] (hg : 0 < g) (hfull : Q*g = q)
    (ha : IsCoprime a (Q:ℤ)) (x U H K : ℕ) :
    ∑ y ∈ range q, centered a q x y U H K g = 0 := by
  let b := fun k : ZMod Q => rowCoeff a x U H K g k
  let F := fun z : ZMod Q => (∑ k ∈ univ.erase 0, b k * char (k*z)).re
  have hd : Q ∣ q := ⟨g,hfull.symm⟩
  let π := ZMod.castHom hd (ZMod Q)
  have he (y : ℕ) : centered a q x y U H K g = F (π y) := by
    unfold F b π
    rw [map_natCast, ← centered_expansion hg hfull ha, Complex.ofReal_re]
  simp_rw [he]
  rw [sum_range_zmod (fun z : ZMod q => F (π z)), sum_red_eq hd F]
  have hz : (∑ z, F z) = 0 := by
    unfold F
    rw [← Complex.re_sum, sum_comm]
    have hu (k : ZMod Q) (hk : k ∈ univ.erase 0) :
        (∑ z : ZMod Q, b k * char (k*z)) = 0 := by
      rw [← mul_sum, orthogonal, ite_eq_right (mem_erase.mp hk).1, mul_zero]
    rw [sum_eq_zero hu, Complex.zero_re]
  rw [hz, mul_zero]

end BeyondBox.HyperTranslate
