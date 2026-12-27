module

public import BeyondBox.ProjectedBoxes.Euler

/-!
# Completed counts for the small common divisors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProjectedBoxes

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def area (I J : Band) : ℝ := (I.len : ℝ) * J.len

def baseline (q : ℕ) (I J : Band) : ℝ :=
  (q.totient : ℝ) / (q : ℝ)^2 * area I J

/-- Shparlinski, Modular Hyperbolas, (10) following Theorem 13.
The two intervals vary independently. -/
def Completion (ε C : ℝ) : Prop :=
  ∀ q : ℕ, 1 < q → ∀ a : ZMod q, IsUnit a → ∀ I J : Band, I.top ≤ q → J.top ≤ q →
    |((hits a I J).card : ℝ) - baseline q I J| ≤ C * (q : ℝ)^ε * Real.sqrt q

variable {q d : ℕ} {I J : Band} {ε C : ℝ} {a : ZMod q}

theorem area_nn (I J : Band) : 0 ≤ area I J := by unfold area; positivity

theorem baseline_nn (q : ℕ) (I J : Band) : 0 ≤ baseline q I J :=
  mul_nonneg (by positivity) (area_nn _ _)

theorem baseline_le (hq : 0 < q) (I J : Band) : baseline q I J ≤ area I J / q := by
  have h : (0 : ℝ) < q := by exact_mod_cast hq
  calc
    _ ≤ (q : ℝ) / (q : ℝ)^2 * area I J := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) (sq_nonneg _))
      (area_nn _ _)
    _ = _ := by field_simp

theorem row_hits (ha : IsUnit a) (I J : Band) (hd : d.Coprime q) :
    ∃ b : ZMod q, IsUnit b ∧ row a I J d = hits b (I.quot d) (J.quot d) := by
  let u : ZMod q := (d : ZMod q)^2
  have hu : IsUnit u := ((ZMod.isUnit_iff_coprime d q).mpr hd).pow 2
  refine ⟨u⁻¹ * a, isUnit_of_dvd_unit ?_ ha, ?_⟩
  · refine ⟨u, ?_⟩
    rw [mul_right_comm, ZMod.inv_mul_of_unit u hu, one_mul]
  · ext z
    rw [mem_row, hits, mem_filter, mem_product]
    apply and_congr_right
    intro _
    change u * (z.1 : ZMod q) * z.2 = a ↔ _ = _
    rw [mul_assoc]
    constructor
    · intro h
      rw [← h, ← mul_assoc, ZMod.inv_mul_of_unit u hu, one_mul]
    · intro h
      rw [h, ← mul_assoc, ZMod.mul_inv_of_unit u hu, one_mul]

theorem quot_area (hI : I.top ≤ q) (hJ : J.top ≤ q) (hd : 0 < d) :
    |area (I.quot d) (J.quot d) - area I J / (d : ℝ)^2| ≤ 2 * q := by
  have hy : ((J.quot d).len : ℝ) ≤ q := Nat.cast_le.mpr
    ((J.quot d).le_top.trans (by rw [Band.quot_top]; exact (Nat.div_le_self _ _).trans hJ))
  have hx : (I.len : ℝ) / d ≤ q :=
    (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd : 1 ≤ (d : ℝ))).trans
      (Nat.cast_le.mpr (I.le_top.trans hI))
  let X : ℝ := I.len / (d : ℝ)
  let Y : ℝ := J.len / (d : ℝ)
  let U : ℝ := (I.quot d).len
  let V : ℝ := (J.quot d).len
  have e : area (I.quot d) (J.quot d) - area I J / (d : ℝ)^2 =
      (U-X)*V + X*(V-Y) := by
    unfold area U V X Y
    ring
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ V by unfold V; positivity),
    abs_of_nonneg (show 0 ≤ X by unfold X; positivity), two_mul]
  exact add_le_add
    ((mul_le_of_le_one_left (Nat.cast_nonneg _) (I.quot_len hd)).trans hy)
    ((mul_le_of_le_one_right (by unfold X; positivity) (J.quot_len hd)).trans hx)

theorem quot_baseline (hq : 0 < q) (hI : I.top ≤ q) (hJ : J.top ≤ q) (hd : 0 < d) :
    |baseline q (I.quot d) (J.quot d) - baseline q I J / (d : ℝ)^2| ≤ 2 := by
  have h : (0 : ℝ) < q := by exact_mod_cast hq
  unfold baseline
  rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg
    (show 0 ≤ (q.totient : ℝ) / (q : ℝ)^2 by positivity)]
  calc
    _ ≤ (q : ℝ) / (q : ℝ)^2 * (2 * q) := mul_le_mul
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) (sq_nonneg _))
      (quot_area hI hJ hd) (abs_nonneg _) (by positivity)
    _ = _ := by field_simp

theorem short_error (hc : Completion ε C) (hC : 0 ≤ C) (hq : 1 < q) (ha : IsUnit a)
    (hI : I.top ≤ q) (hJ : J.top ≤ q) (hd : 0 < d) :
    |(μ d : ℝ) * mass a I J d - baseline q I J * coeff q d| ≤
      C * (q : ℝ)^ε * Real.sqrt q + 2 := by
  by_cases h : d.Coprime q
  · obtain ⟨b,hb,he⟩ := row_hits ha I J h
    have hc' := hc q hq b hb (I.quot d) (J.quot d)
      (by rw [Band.quot_top]; exact (Nat.div_le_self _ _).trans hI)
      (by rw [Band.quot_top]; exact (Nat.div_le_self _ _).trans hJ)
    rw [coeff, ite_eq_left h, mass, he, show baseline q I J * ((μ d : ℝ) / (d : ℝ)^2) =
      (μ d : ℝ) * (baseline q I J / (d : ℝ)^2) by ring, ← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_mu d)).trans
      ((abs_sub_le _ (baseline q (I.quot d) (J.quot d)) _).trans
        (add_le_add hc' (quot_baseline (by omega) hI hJ hd)))
  · rw [coeff, ite_eq_right h, mass, row_empty ha I J h]
    simp only [card_empty, Nat.cast_zero, mul_zero, sub_zero, abs_zero]
    positivity

end BeyondBox.ProjectedBoxes
