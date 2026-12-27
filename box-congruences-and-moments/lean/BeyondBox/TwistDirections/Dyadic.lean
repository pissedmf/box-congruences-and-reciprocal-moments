module

public import BeyondBox.TwistKummer.Supported
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform box counts and dyadic summation
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.TwistDirections

open BeyondBox.TwistKummer
open scoped Topology

def logs (B : ℝ) := 1 + Real.log B / Real.log 2

variable {V : Type*} {B M : ℝ}

theorem logs_pos (hB : 1 ≤ B) : 0 < logs B := by
  have hl := Real.log_nonneg hB
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold logs
  positivity

/-- A shell lemma for arbitrary finite weighted sets. -/
theorem dyadic_sum (S : Finset V) (h f : V → ℝ) (hB : 1 ≤ B) (hM : 0 ≤ M)
    (hsize : ∀ y ∈ S, h y ∈ Set.Icc 1 B)
    (hbound : ∀ D : ℝ, 1 ≤ D → D ≤ B → ∀ T : Finset V, T ⊆ S →
      (∀ y ∈ T, D ≤ h y ∧ h y < 2*D) → ∑ y ∈ T, f y ≤ M) :
    ∑ y ∈ S, f y ≤ logs B * M := by
  have he (y : V) := exists_nat_pow_near (le_max_left (1:ℝ) (h y)) (show (1:ℝ) < 2 by norm_num)
  choose i hi hi' using he
  have hs (y) (hy : y ∈ S) : 2^i y ≤ h y ∧ h y < 2*2^i y := by
    have hh := (hsize y hy).1
    exact ⟨by simpa [max_eq_right hh] using hi y,
      by simpa [max_eq_right hh, pow_succ'] using hi' y⟩
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let N := ⌊Real.log B / Real.log 2⌋₊
  have hk : ∀ y ∈ S, i y ∈ range (N+1) := by
    intro y hy
    rw [mem_range, Nat.lt_succ_iff]
    refine Nat.le_floor ((le_div_iff₀ h2).mpr ?_)
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) ((hs y hy).1.trans (hsize y hy).2)
  have hN : (N:ℝ) ≤ Real.log B / Real.log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg hB) h2.le)
  rw [← sum_fiberwise_of_maps_to hk f]
  have hsum (j : ℕ) (hj : j ∈ range (N+1)) :
      (∑ y ∈ S.filter (fun y => i y = j), f y) ≤ M := by
    have hj' : (j:ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hx : (2:ℝ)^j ≤ B := by
      rw [← Real.log_le_log_iff (by positivity) (by linarith : 0 < B), Real.log_pow]
      exact (le_div_iff₀ h2).mp (hj'.trans hN)
    refine hbound _ (one_le_pow₀ (by norm_num)) hx _ (filter_subset _ _) ?_
    intro y hy
    obtain ⟨hy,hiy⟩ := mem_filter.mp hy
    exact hiy ▸ hs y hy
  refine (sum_le_sum hsum).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (by unfold logs; linarith) hM

def BoxControl (h q : V → ℝ) (B M : ℝ) : Prop :=
  ∀ H Y : ℝ, 1 ≤ H → H ≤ B → 1 ≤ Y → ∀ S : Finset V,
    (∀ v ∈ S, h v ≤ H ∧ Y ≤ q v) → (S.card:ℝ) ≤ M * (1 + H^2/Y)

theorem box_control {h q : V → ℝ} (H : BoxBound h q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, BoxControl h q (X^2) (X^ε) := by
  obtain ⟨C,hC,hb⟩ := H (ε/4) (by positivity)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0 < ε/2 by positivity)).eventually
      (eventually_ge_atTop C)] with X hX hCX
  intro r y hr hr' hy S hs
  have hx : 0 < X := by linarith
  have hp : r^(ε/4) ≤ X^(ε/2) := by
    calc
      _ ≤ (X^2)^(ε/4) := Real.rpow_le_rpow (by linarith) hr' (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast_mul hx.le]
        congr 1
        push_cast
        ring
  refine (hb r y hr hy S hs).trans ?_
  have hr0 : 0 < r := by linarith
  have hy0 : 0 < y := by linarith
  have hprod : C * r^(ε/4) ≤ X^ε := by
    convert mul_le_mul hCX hp (by positivity)
      (by positivity) using 1
    rw [← Real.rpow_add hx, add_halves]
  exact mul_le_mul_of_nonneg_right hprod (by positivity)

end BeyondBox.TwistDirections
