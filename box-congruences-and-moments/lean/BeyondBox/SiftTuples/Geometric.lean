module

public import BeyondBox.SiftTuples.Brun
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Capped geometric laws and a uniform exponential moment bound
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

/-- The final cell contains the full tail. It allows exact finite computations with
arbitrary sets of atoms by placing the cap above their exponents. -/
def geo (r : ℝ) (C : ℕ) (e : Fin (C+1)) : ℝ :=
  if e.val = C then r ^ C else (1 - r) * r ^ e.val

theorem geo_nonneg {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (C : ℕ) (e : Fin (C+1)) :
    0 ≤ geo r C e := by
  unfold geo
  split
  · exact pow_nonneg hr.1 _
  · exact mul_nonneg (sub_nonneg.mpr hr.2) (pow_nonneg hr.1 _)

theorem geo_zero (r : ℝ) {C : ℕ} (h : 0 < C) : geo r C 0 = 1 - r := by
  simp [geo, h.ne]

theorem geo_succ (r : ℝ) (C : ℕ) (e : Fin (C+1)) :
    geo r (C+1) e.succ = r * geo r C e := by
  simp only [geo, Fin.val_succ, Nat.succ_inj]
  split <;> ring

theorem geo_sum (r : ℝ) (C : ℕ) : ∑ e, geo r C e = 1 := by
  induction C with
  | zero => simp [geo]
  | succ C ih =>
    rw [Fin.sum_univ_succ, geo_zero _ (Nat.succ_pos _)]
    simp_rw [geo_succ]
    rw [← mul_sum, ih]
    ring

private theorem geometric_finite {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (C : ℕ) :
    (∑ e : Fin (C+1), t ^ e.val) ≤ 1 / (1-t) := by
  have ha : 0 < 1-t := sub_pos.mpr ht'
  induction C with
  | zero =>
    change (∑ e : Fin 1, t ^ e.val) ≤ 1 / (1-t)
    rw [Fin.sum_univ_one, Fin.val_zero, pow_zero]
    exact (le_div_iff₀ ha).mpr (by linarith)
  | succ C ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ, ← sum_mul]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right ih ht)).trans_eq ?_
    field_simp
    ring

theorem geo_moment {r u : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hu : 0 ≤ u) (hu' : u ≤ 3/2) (C : ℕ) :
    (∑ e : Fin (C+1), geo r C e * u ^ e.val) ≤ Real.exp (6*r) := by
  have hut : r*u ≤ 3/2*r := by linarith [mul_le_mul_of_nonneg_left hu' hr]
  have hrt : r*u < 1 := by linarith
  calc
    _ ≤ ∑ e : Fin (C+1), (r*u) ^ e.val := by
      refine sum_le_sum fun e _ => ?_
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hu _)
      unfold geo
      split
      · rename_i h
        rw [h]
      · exact mul_le_of_le_one_left (pow_nonneg hr _) (sub_le_self _ hr)
    _ ≤ 1 / (1-r*u) := geometric_finite (mul_nonneg hr hu) hrt C
    _ ≤ 6*r + 1 := by
      rw [div_le_iff₀ (sub_pos.mpr hrt)]
      have h : 0 ≤ 6*r + 1 := by positivity
      have hx := mul_le_mul_of_nonneg_left hut h
      nlinarith [mul_le_mul_of_nonneg_left hr' hr]
    _ ≤ _ := Real.add_one_le_exp _

theorem prime_reciprocal {p : ℕ} (hp : Nat.Prime p) :
    1 / (p : ℝ) ∈ Set.Icc (0:ℝ) (1/2) := by
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)⟩

theorem prime_rate {p : ℕ} (hp : Nat.Prime p) :
    1 / (p : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(prime_reciprocal hp).1, (prime_reciprocal hp).2.trans (by norm_num)⟩

/-- Exponents for a finite prime set, each capped at `C`. -/
abbrev Exps (P : Finset ℕ) (C : ℕ) := P → Fin (C+1)

def geoLaw (P : Finset ℕ) (C : ℕ) (x : Exps P C) : ℝ :=
  ∏ p : P, geo (1 / (p.val : ℝ)) C (x p)

theorem geoLaw_nonneg {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {C : ℕ} (x : Exps P C) : 0 ≤ geoLaw P C x :=
  prod_nonneg fun p _ => geo_nonneg (prime_rate (hp p p.property)) _ _

theorem geoLaw_sum (P : Finset ℕ) (C : ℕ) : ∑ x, geoLaw P C x = 1 := by
  unfold geoLaw
  rw [← Fintype.prod_sum]
  simp [geo_sum]

theorem cast_prod_rpow {ι : Type*} (T : Finset ι) (f : ι → ℕ) (s : ℝ) :
    (↑(∏ x ∈ T, f x) : ℝ) ^ s = ∏ x ∈ T, (f x : ℝ) ^ s := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    rw [prod_insert hx, prod_insert hx, Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity), ih]

end BeyondBox.SiftTuples
