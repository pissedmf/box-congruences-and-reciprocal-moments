module

public import BeyondBox.BilliardLaw.Inversion
public import BeyondBox.BilliardLaw.Chart

/-!
# A two-coordinate upper sieve with uniform error
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

def lifted (N A : ℕ) (r : ℤ) : ℝ :=
  ∑ d ∈ Icc 1 N, if ((A * d : ℕ) : ℤ) ∣ r then sieveWeight N d else 0

def eligible (z : ℝ) (A : ℕ) (r : ℤ) : Prop :=
  A ∣ r.natAbs ∧ Rough z (r.natAbs / A)

theorem lifted_on_rough {z : ℝ} (hz : 2 ≤ z) {A : ℕ} {r : ℤ}
    (hr : eligible z A r) : lifted ⌊z⌋₊ A r = sieveMass ⌊z⌋₊ := by
  have hN : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by push_cast; linarith)
  unfold lifted
  rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hN⟩)]
  · rw [mul_one, ite_eq_left (Int.natCast_dvd.mpr hr.1), weight_one]
  intro d hd hd₁
  refine ite_eq_right fun h => ?_
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd₁
  have hdv := (Nat.dvd_div_iff_mul_dvd hr.1).mpr (Int.natCast_dvd.mp h)
  have hpd' := Nat.le_of_dvd (show 0 < d from (mem_Icc.mp hd).1) hpd
  exact (hr.2 p hp (dvd_trans hpd hdv)).not_ge
    ((Nat.cast_le.mpr (hpd'.trans (mem_Icc.mp hd).2)).trans (Nat.floor_le (by linarith)))

theorem lifted_sq (N A : ℕ) (r : ℤ) :
    lifted N A r ^ 2 = ∑ p ∈ weightPairs N,
      if ((A * period p : ℕ) : ℤ) ∣ r then pairWeight N p else 0 := by
  rw [sq, lifted, sum_mul_sum, weightPairs, sum_product]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  simp only [pairWeight, period, ← Nat.lcm_mul_left, Int.natCast_dvd, Nat.lcm_dvd_iff]
  split_ifs <;> simp_all

namespace Chart

variable (F : Chart)

def sifted (H B : ℤ) (A E : ℕ) (z : ℝ) :=
  (box H B).filter fun x => eligible z A (F.R x) ∧ eligible z E (F.S x)

def rawCount (H B : ℤ) (A E N : ℕ) : ℝ :=
  ∑ p ∈ weightPairs N, ∑ q ∈ weightPairs N,
    pairWeight N p * pairWeight N q *
      (F.grid H B (A * period p : ℕ) (E * period q : ℕ)).card

theorem lift_expansion (H B : ℤ) (A E N : ℕ) :
    ∑ x ∈ box H B, lifted N A (F.R x) ^ 2 * lifted N E (F.S x) ^ 2 =
      F.rawCount H B A E N := by
  simp_rw [lifted_sq, sum_mul_sum]
  unfold rawCount
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_comm _ (Nat.cast _), ← nsmul_eq_mul, ← sum_const, grid, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp_all

theorem rawCount_lower (H B : ℤ) (A E : ℕ) {z : ℝ} (hz : 2 ≤ z) :
    ((F.sifted H B A E z).card : ℝ) * sieveMass ⌊z⌋₊ ^ 4 ≤ F.rawCount H B A E ⌊z⌋₊ := by
  rw [← lift_expansion, ← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show F.sifted H B A E z ⊆ box H B from filter_subset _ _)
    (fun x _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  refine sum_le_sum fun x hx => ?_
  obtain ⟨_,hr,hs⟩ := mem_filter.mp hx
  rw [lifted_on_rough hz hr, lifted_on_rough hz hs]
  exact le_of_eq (by ring)

end Chart

theorem pairWeight_bound {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ weightPairs N) :
    |pairWeight N p| ≤ ((N : ℝ) * sieveMass N) ^ 2 := by
  have h (d : ℕ) (hd : d ∈ Icc 1 N) : |sieveWeight N d| ≤ (N : ℝ) * sieveMass N :=
    (weight_abs N d).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_Icc.mp hd).2) (sieveMass_nonneg _))
  rw [pairWeight, abs_mul, sq]
  exact mul_le_mul_of_nonneg (h _ (mem_product.mp hp).1) (h _ (mem_product.mp hp).2)
    (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (sieveMass_nonneg _))

theorem card_weightPairs (N : ℕ) : (weightPairs N).card = N ^ 2 := by
  simp [weightPairs, card_product, Nat.card_Icc, sq]

namespace Chart

variable (F : Chart) {H B : ℤ} {A E N : ℕ}

theorem error_term (hH : 0 ≤ H) (hB : H ≤ B) (hA : 0 < A) (hE : 0 < E)
    (hsize : (A : ℝ) * E * (N : ℝ) ^ 4 ≤ B)
    {p q : ℕ × ℕ} (hp : p ∈ weightPairs N) (hq : q ∈ weightPairs N) :
    pairWeight N p * pairWeight N q *
      (F.grid H B (A * period p : ℕ) (E * period q : ℕ)).card ≤
    (H * (B : ℝ) / (A * (E : ℝ))) *
        (pairWeight N p / period p * (pairWeight N q / period q)) +
      ((N : ℝ) * sieveMass N) ^ 4 * (3 * B) := by
  have hp' : 0 < period p := (period_bounds hp).1
  have hq' : 0 < period q := (period_bounds hq).1
  have hd : 0 < ((A * period p : ℕ) : ℤ) := by positivity
  have he : 0 < ((E * period q : ℕ) : ℤ) := by positivity
  have hu : (period p : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast (period_bounds hp).2
  have hv : (period q : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast (period_bounds hq).2
  have h₁ : (A * (period p : ℝ)) * (E * (period q : ℝ)) ≤ B := by
    refine le_trans ?_ hsize
    rw [mul_mul_mul_comm, show (N : ℝ) ^ 4 = (N : ℝ) ^ 2 * (N : ℝ) ^ 2 by ring]
    gcongr
  have hg := F.grid_error hH (hH.trans hB) hd he
  push_cast at hg
  have hg' := hg.trans (show (H : ℝ) + B + A * (period p : ℝ) * (E * (period q : ℝ)) ≤
      3 * B by linarith [show (H : ℝ) ≤ B by exact_mod_cast hB])
  have hw : |pairWeight N p * pairWeight N q| ≤ ((N : ℝ) * sieveMass N) ^ 4 := by
    rw [abs_mul, show ((N : ℝ) * sieveMass N) ^ 4 =
      ((N : ℝ) * sieveMass N) ^ 2 * ((N : ℝ) * sieveMass N) ^ 2 by ring]
    exact mul_le_mul_of_nonneg (pairWeight_bound hp) (pairWeight_bound hq)
      (abs_nonneg _) (sq_nonneg _)
  have he' := mul_le_mul_of_nonneg hw hg' (abs_nonneg _) ((abs_nonneg _).trans hg')
  rw [← abs_mul, mul_sub] at he'
  have h := (le_abs_self _).trans he'
  push_cast
  rw [sub_le_iff_le_add', show pairWeight N p * pairWeight N q *
      (H * (B : ℝ) / (A * (period p : ℝ) * (E * (period q : ℝ)))) =
      H * (B : ℝ) / (A * (E : ℝ)) *
        (pairWeight N p / period p * (pairWeight N q / period q)) by
          field_simp] at h
  exact h

theorem rawCount_upper (hH : 0 ≤ H) (hB : H ≤ B) (hA : 0 < A) (hE : 0 < E)
    (hsize : (A : ℝ) * E * (N : ℝ) ^ 4 ≤ B) :
    F.rawCount H B A E N ≤ H * (B : ℝ) / (A * (E : ℝ)) * sieveMass N ^ 2 +
       3 * (B : ℝ) * (N : ℝ) ^ 8 * sieveMass N ^ 4 := by
  have hB' := hH.trans hB
  let U := H * (B : ℝ) / (A * (E : ℝ))
  let V := ((N : ℝ) * sieveMass N) ^ 4 * (3 * B)
  let f := fun p => pairWeight N p / (period p : ℝ)
  have hU : 0 ≤ U := by unfold U; positivity
  calc
    _ ≤ ∑ p ∈ weightPairs N, ∑ q ∈ weightPairs N, (U * (f p * f q) + V) :=
      sum_le_sum fun _ hp => sum_le_sum fun _ hq => F.error_term hH hB hA hE hsize hp hq
    _ = U * (∑ p ∈ weightPairs N, f p) ^ 2 + 3 * (B : ℝ) * (N : ℝ) ^ 8 * sieveMass N ^ 4 := by
      simp_rw [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul, card_weightPairs]
      unfold V
      push_cast
      ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (quadratic_nonneg N) (quadratic_le N) 2) hU) _

private lemma absorb {a b t n z g r : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t)
    (hn : 0 ≤ n) (hz : 2 ≤ z) (hnz : n ≤ z) (hg : log z ≤ 2 * g)
    (hs : a * z ^ 10 ≤ t)
    (hr : r * g ^ 4 ≤ t * b / a * g ^ 2 + 3 * b * n ^ 8 * g ^ 4) :
    r ≤ 7 * t * b / (a * (log z) ^ 2) := by
  have hl : 0 < log z := log_pos (by linarith)
  have hg' : 0 < g := by linarith
  have hlz : log z ≤ z := by linarith [log_le_sub_one_of_pos (by linarith : 0 < z)]
  have hx : a * n ^ 8 * (log z) ^ 2 ≤ t := by
    refine le_trans ?_ hs
    rw [show z ^ 10 = z ^ 8 * z ^ 2 by ring, ← mul_assoc]
    gcongr
  calc
    _ ≤ t * b / (a * g ^ 2) + 3 * b * n ^ 8 := by
      rw [← mul_le_mul_iff_left₀ (show 0 < g ^ 4 by positivity), add_mul]
      convert hr using 1
      field_simp
    _ ≤ 4 * t * b / (a * log z ^ 2) + 3 * t * b / (a * log z ^ 2) := by
      apply add_le_add
      · have hlog := pow_le_pow_left₀ hl.le hg 2
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left hlog ht]
      · field_simp
        linarith
    _ = _ := by ring

theorem sieve (hH : 0 < H) (hB : H ≤ B) (hA : 0 < A) (hE : 0 < E)
    {z : ℝ} (hz : 2 ≤ z) (hs : (A : ℝ) * E * z ^ 10 ≤ H) :
    ((F.sifted H B A E z).card : ℝ) ≤ 7 * H * (B : ℝ) / (A * (E : ℝ) * log z ^ 2) := by
  have hN := Nat.floor_le (show 0 ≤ z by linarith)
  have hsize : (A : ℝ) * E * (⌊z⌋₊ : ℝ) ^ 4 ≤ B := by
    refine le_trans ?_ (hs.trans (by exact_mod_cast hB))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (pow_le_pow_left₀ (by positivity) hN 4).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ z) (by decide : 4 ≤ 10))
  have hB' := lt_of_lt_of_le hH hB
  exact absorb (by positivity) (by positivity) (by positivity) (by positivity) hz hN
    (log_le_sieveMass (by linarith)) hs ((F.rawCount_lower H B A E hz).trans
      (F.rawCount_upper hH.le hB hA hE hsize))

end Chart

end BeyondBox.BilliardLaw
