module

public import BeyondBox.BilliardTable.Harmonic
public import BeyondBox.BilliardTable.Kernel

/-!
# Prime bins, reciprocal weights and uniform distortion
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

variable {m : ℕ} {T U : ℝ}

/-- The extra dyadic factor lets us reuse half-open bins, with the sieve
cutoff strictly below the next bin even at an endpoint. -/
def bin (T : ℝ) (j : ℕ) :=
  segment (binScale T (j+1)) (binScale T (j+1+1))

theorem binScale_mono (hT : 0 ≤ T) : Monotone (binScale T) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hT

theorem binScale_big (hT : 20 ≤ T) (j : ℕ) : 20 ≤ binScale T j :=
  hT.trans ((le_of_eq (by simp [binScale] : T = binScale T 0)).trans
    (binScale_mono (by linarith : 0 ≤ T) (Nat.zero_le j)))

theorem bin_estimate (mt : Mertens) (hT : 20 ≤ T) (j : ℕ) :
    |mass (bin T j) - log 2| ≤ 2 / binScale T (j+1) ^ 2 := by
  have hu := binScale_big hT (j+1)
  unfold bin
  rw [binScale_succ T (j+1)]
  have he := mass_estimate mt hu
    (show binScale T (j+1) ≤ 2 * binScale T (j+1) by linarith)
  rwa [log_mul (by norm_num) (by linarith), add_sub_cancel_right] at he

theorem bin_half (mt : Mertens) (hT : 20 ≤ T) (j : ℕ) :
    1 / 2 ≤ mass (bin T j) := by
  have h := binScale_big hT (j+1)
  have he := (bin_estimate mt hT j).trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℝ) < 20^2)
      (pow_le_pow_left₀ (by norm_num) h 2))
  linarith [(abs_le.mp he).1, log_two_gt_d9]

theorem bin_disjoint (hT : 0 < T) {j k p : ℕ} (hp : p ∈ bin T j)
    (hq : p ∈ bin T k) : j = k := by
  have hle (j k : ℕ) (h : p ∈ bin T j) (h' : p ∈ bin T k) : k ≤ j := by
    by_contra! hk
    have hu := binScale_mono hT.le (show j+1+1 ≤ k+1 by omega)
    exact ((mem_segment.mp h).2.2.trans_le hu).not_ge (mem_segment.mp h').2.1
  exact le_antisymm (hle _ _ hq hp) (hle _ _ hp hq)

def bins (mt : Mertens) (hT : 20 ≤ T) (m : ℕ) : Buckets (Fin m) where
  primes j := bin T j.val
  prime _ _ hp := (mem_segment.mp hp).1
  separate _ _ _ hp hq := Fin.ext (bin_disjoint (by linarith) hp hq)
  pos j := lt_of_lt_of_le (by norm_num) (bin_half mt hT j)

theorem bin_interval (mt : Mertens) (hT : 20 ≤ T) (j : ℕ) (x : ℝ) :
    mass ((bin T j).filter fun p => |log p - x| ≤ 2) ≤ 7 / binScale T (j+1) := by
  let t := binScale T (j+1)
  let u := max t (x-2)
  have ht : 20 ≤ t := binScale_big hT _
  have hu : t ≤ u := le_max_left _ _
  have hp : 0 < u := by linarith
  have he : (bin T j).filter (fun p : ℕ => |log p - x| ≤ 2) ⊆ segment u (u+5) := by
    intro p hp
    obtain ⟨hq,hq'⟩ := mem_filter.mp hp
    obtain ⟨pp,hl,_⟩ := mem_segment.mp hq
    obtain ⟨h₁,h₂⟩ := abs_le.mp hq'
    exact mem_segment.mpr ⟨pp, max_le hl (by linarith),
      by have : x-2 ≤ u := le_max_right _ _; linarith⟩
  refine (mass_mono he).trans ?_
  have hm := (abs_le.mp (mass_estimate mt (ht.trans hu)
    (show u ≤ u+5 by linarith))).2
  have hl := log_le_sub_one_of_pos (show 0 < (u+5)/u by positivity)
  rw [log_div (by positivity) hp.ne'] at hl
  refine le_trans ?_ (div_le_div_of_nonneg_left (by norm_num) (by linarith : 0 < t) hu)
  have hi : (u+5)/u - 1 + 2/u^2 ≤ 7/u := by field_simp; linarith
  linarith

theorem bin_log (mt : Mertens) (hT : 20 ≤ T) (j : ℕ) :
    |log (mass (bin T j)) - log (log 2)| ≤ 4 / binScale T (j+1) ^ 2 := by
  let s := mass (bin T j)
  have hs : 1 / 2 ≤ s := bin_half mt hT _
  have hl : 1 / 2 ≤ log 2 := by linarith [log_two_gt_d9]
  have ha (x y : ℝ) (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) :
      log x - log y ≤ 2 * |x-y| := by
    have hp : 0 < y := by linarith
    rw [← log_div (by linarith) hp.ne']
    refine (log_le_sub_one_of_pos (div_pos (by linarith) hp)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    linarith [le_abs_self (x-y), mul_le_mul_of_nonneg_left hy (abs_nonneg (x-y))]
  have he := ha _ _ hl hs
  rw [abs_sub_comm] at he
  have hi : |s - log 2| ≤ 2 / binScale T (j+1) ^ 2 := bin_estimate mt hT _
  change |log s - log (log 2)| ≤ _
  have hu : 4 / binScale T (j+1)^2 = 2 * (2 / binScale T (j+1)^2) := by ring
  rw [hu]
  exact abs_le.mpr ⟨by linarith, by linarith [ha _ _ hs hl]⟩

end BeyondBox.BilliardTable

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

structure Wide (T : ℝ) : Prop where
  large : 20 ≤ T
  error : 64 * (∑' j, geo (1/4) j) ≤ T^2

theorem exists_wide : ∃ T, Wide T := by
  let S := ∑' j, geo (1/4) j
  refine ⟨max 20 (64*S), le_max_left _ _, ?_⟩
  have hl : 20 ≤ max 20 (64*S) := le_max_left _ _
  exact (le_max_right _ _).trans
    (le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 20).trans hl) (by decide : 2 ≠ 0))

variable {m : ℕ} {T : ℝ} {n : Counts m}

def loss (T : ℝ) (j : ℕ) := 8 * ((j:ℝ)+1)^2 / (binScale T (j+1))^2

theorem loss_sum (hT : Wide T) (m : ℕ) : ∑ j : Fin m, loss T j.val ≤ 1 / 8 := by
  have ht : 0 < T := by linarith [hT.large]
  have he (j : ℕ) : loss T j ≤ (8 / T^2) * geo (1/4) j := by
    unfold loss geo binScale
    have heq : (T * (2:ℝ)^(j+1))^2 = T^2 * (4:ℝ)^j * 4 := by
      rw [pow_succ (2:ℝ) j, mul_pow, mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
      norm_num
      ring
    rw [heq, one_div_pow]
    field_simp
    nlinarith [sq_nonneg ((j:ℝ)+1)]
  rw [Fin.sum_univ_eq_sum_range]
  refine (sum_le_sum fun i _ => he i).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ((geo_sum (by norm_num : (0:ℝ) < 1 / 4)
    (by norm_num)).sum_le_tsum _ (fun i _ => geo_nonneg (by norm_num) i)) (by positivity)).trans ?_
  field_simp
  linarith [hT.error]

theorem factor_bounds (mt : Mertens) (hT : Wide T) (hn : Above n) :
    exp (-1) * (log 2) ^ used n m ≤ (bins mt hT.large m).factor n ∧
    (bins mt hT.large m).factor n ≤ exp 1 * (log 2) ^ used n m := by
  let D := bins mt hT.large m
  have hD := D.positive n
  have hp : 0 < log 2 := by positivity
  have ht : 0 < T := by linarith [hT.large]
  have he : |log (D.factor n) - log ((log 2) ^ used n m)| ≤ 1 := by
    have hlog : log (D.factor n) = ∑ j, (n j:ℝ) * log (mass (D.primes j)) := by
      rw [Buckets.factor, log_prod (fun i _ => (pow_pos (D.pos i) _).ne')]
      exact sum_congr rfl fun j _ => log_pow _ _
    rw [hlog, log_pow, used_all, Nat.cast_sum, sum_mul, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      ((loss_sum hT m).trans (by norm_num : (1:ℝ) / 8 ≤ 1)))
    refine sum_le_sum fun j _ => ?_
    rw [← mul_sub, abs_mul, Nat.abs_cast]
    refine (mul_le_mul_of_nonneg_left (bin_log mt hT.large j.val)
      (Nat.cast_nonneg (n j))).trans ?_
    have h : (n j:ℝ) ≤ j.val + 1 := by exact_mod_cast hn.few j
    rw [← mul_div_assoc, loss]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  obtain ⟨hl,hu⟩ := abs_le.mp he
  change _ ≤ D.factor n ∧ D.factor n ≤ _
  rw [← log_le_log_iff (by positivity) hD, ← log_le_log_iff hD (by positivity),
    log_mul (exp_pos _).ne' (by positivity), log_mul (exp_pos _).ne' (by positivity),
    log_exp, log_exp]
  constructor <;> linarith

end BeyondBox.BilliardTable
