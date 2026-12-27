module

public import BeyondBox.HyperTranslate.Exclusions
public import BeyondBox.HyperTranslate.AllRows

/-!
# Quantitative bounds for the removed pairs and the extreme frequencies
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Size (segmentN)
open Pairs.Targets (progression)
open HyperCompletion
open scoped ComplexConjugate

variable {a : ℤ} {q Q U H K g x X : ℕ} [NeZero Q] {L : ℕ → ℝ} {D B : ℝ}

theorem restricted_split (a : ℤ) (x U H K g Q X : ℕ) [NeZero Q] (D : ℝ) :
    (rowBlock a x U H K g Q X : ℂ) =
      restrictedBlock a x U H K g Q X (separated (K/g) D) +
      restrictedBlock a x U H K g Q X (discarded (K/g) D) := by
  rw [← restricted_full, restrictedBlock, restrictedBlock, restrictedBlock,
    ← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_add]
  congr 1
  rw [add_comm]
  exact (sum_sdiff (filter_subset _ _)).symm

theorem restricted_removed (hl : Subpower L) (h : BoxBound L)
    (d : GroupData a q Q U H K g) (hx : 0 < X)
    (hd : (g:ℝ) ≤ D) (hd' : 2*D^2 ≤ K) (x : ℕ) :
    ‖restrictedBlock a x U H K g Q X (discarded (K/g) D)‖ ≤
      (3 + tauMax q) * (rowLoss L q * 2 * (mass q U H + mass q U H^2 / K)) / D := by
  have hq := d.lower.le.trans d.le
  have ht := subpower_tauMax.pos hq
  have hr := (rowLoss_subpower hl).pos hq
  have hp : 0 < D := lt_of_lt_of_le (Nat.cast_pos.mpr d.group_pos) hd
  have hm := (Nat.div_le_self K g).trans (d.targets.trans d.short)
  have hdeg := discarded_degree hm hp (floor_ge_gap d.group_pos hd hd')
  refine (restricted_le (by positivity) hdeg a x U H Q hx).trans ?_
  have hu := (price_gain hl h d (by norm_num) (gain_uniform hx Q H) x).trans
    (mul_le_mul_of_nonneg_left (price_basic d.group_pos q U H K) (by positivity))
  have hv := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (show 0 ≤ 3+tauMax q by positivity)) hp.le
  exact (by ring : (3 + tauMax q) * (((K/g:ℕ):ℝ)/D) * blockPrice a x U H K g Q X =
    (3 + tauMax q) * (((K/g:ℕ):ℝ)*blockPrice a x U H K g Q X) / D).trans_le hv

theorem large_divisor (hl : Subpower L) (h : BoxBound L)
    (d : GroupData a q Q U H K g) (hx : 0 < X)
    (hd : D < (g:ℝ)) (hp : 0 < D) (x : ℕ) :
    rowBlock a x U H K g Q X ≤
      (3 + tauMax q) * (rowLoss L q * 2 * (mass q U H + mass q U H^2 / K)) / D := by
  have hq := d.lower.le.trans d.le
  have ht := subpower_tauMax.pos hq
  have hr := (rowLoss_subpower hl).pos hq
  have hg : (1:ℝ) ≤ g := by exact_mod_cast d.group_pos
  have hm := mass_nonneg q U H
  refine (uniform_row_block hl h d hx x).trans ?_
  have h₁ : mass q U H / (g:ℝ)^2 ≤ mass q U H / D :=
    div_le_div_of_nonneg_left hm hp (hd.le.trans (le_self_pow₀ hg (by decide)))
  have h₂ : mass q U H^2 / ((K:ℝ)*g) ≤ mass q U H^2 / K / D := by
    rw [← div_div]
    exact div_le_div_of_nonneg_left (by positivity) hp hd.le
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)).trans ?_
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by linarith)) hp.le

theorem large_frequency (hl : Subpower L) (h : BoxBound L)
    (d : GroupData a q Q U H K g) (hx : 0 < X)
    (hb : 0 < B) (hle : B/g ≤ X) (x : ℕ) :
    rowBlock a x U H K g Q X ≤
      rowLoss L q * (4*q/(B*H)) * (mass q U H + mass q U H^2 / K) := by
  have hr := (rowLoss_subpower hl).pos (d.lower.le.trans d.le)
  have hh := d.side
  have hg := d.group_pos
  have hm := mass_nonneg q U H
  have ht : 4*(Q:ℝ)/(X*H) ≤ 4*q/(B*H) := by
    have he := (div_le_iff₀ (by positivity : (0:ℝ) < g)).mp hle
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← d.full, Nat.cast_mul]
    exact (by ring : 4*(Q:ℝ)*(B*H) = (4*Q*H)*B).trans_le
      ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))
  refine (rowBlock_le _ _ _ _ _ _ _ hx).trans
    ((price_gain hl h d (by positivity) (gain_large hx hh Q) x).trans ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht hr.le)
    (price_basic hg q U H K) (by positivity) (by positivity)

theorem small_coefficient (hl : Subpower L) (h : BoxBound L)
    (d : GroupData a q Q U H K g) {k : ZMod Q} (hk : k ≠ 0) (x : ℕ) :
    ‖rowCoeff a x U H K g k‖ ≤
      9 * smallLoss L q * (mass q U H/K) := by
  have hs := dilates_short hl h d.le d.unit hk d.group_pos
    (d.group_le.trans d.targets) d.targets x
  rw [rowCoeff, norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (mul_le_mul (progression_trivial _ _) hs
    (norm_nonneg _) (Nat.cast_nonneg _)) (by positivity)).trans_eq ?_
  unfold mass
  rw [show (q:ℝ) = Q*(g:ℝ) by exact_mod_cast d.full.symm]
  ring

theorem small_frequency (hl : Subpower L) (h : BoxBound L)
    (d : GroupData a q Q U H K g) (hX : (X:ℝ) ≤ B) (x : ℕ) :
    rowBlock a x U H K g Q X ≤
      4 * B * (9 * smallLoss L q * (mass q U H/K))^2 := by
  have hc : ((shell Q X).card:ℝ) ≤ 4*B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hX (by norm_num : (0:ℝ) ≤ 4))
    exact_mod_cast shell_card (Q:=Q) X
  refine (common_bound (S:=shell Q X)
    (fun k hk => pow_le_pow_left₀ (norm_nonneg _) (small_coefficient hl h d
      (mem_shell.mp hk).1 x) 2)).trans ?_
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

end BeyondBox.HyperTranslate
