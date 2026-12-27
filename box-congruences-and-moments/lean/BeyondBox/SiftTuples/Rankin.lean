module

public import BeyondBox.SiftTuples.Geometric
public import BeyondBox.SiftTuples.Atom

/-!
# Exact small atoms and the Rankin estimate for the rest
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

variable {P : Finset ℕ} {C : ℕ}

/-- Interpret a capped exponent vector as a function on the natural numbers. -/
def profile (x : Exps P C) (p : ℕ) : ℕ :=
  if h : p ∈ P then (x ⟨p,h⟩).val else 0

def smoothPart (x : Exps P C) : ℕ := part P (profile x)

theorem smoothPart_prod (x : Exps P C) :
    smoothPart x = ∏ p : P, p.val ^ (x p).val := by
  unfold smoothPart part
  rw [← prod_attach P]
  change _ = ∏ p ∈ P.attach, p.val ^ (x p).val
  exact prod_congr rfl fun p _ => by simp [profile, p.property]

theorem density_pos (hp : ∀ p ∈ P, Nat.Prime p) : 0 < density P := by
  refine prod_pos fun p h => ?_
  exact sub_pos.mpr ((prime_reciprocal (hp p h)).2.trans_lt (by norm_num))

theorem no_cap {D : ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (hD : D < 2 ^ C)
    {x : Exps P C} (hx : smoothPart x ≤ D) (p : P) : (x p).val < C := by
  by_contra h
  have hh : (x p).val = C := le_antisymm (Nat.le_of_lt_succ (x p).isLt) (le_of_not_gt h)
  have hdiv : p.val ^ (x p).val ∣ smoothPart x := by
    rw [smoothPart_prod]
    exact dvd_prod_of_mem (fun q : P => q.val ^ (x q).val) (mem_univ p)
  have hpw := Nat.le_of_dvd (part_pos hp (profile x)) hdiv
  rw [hh] at hpw
  exact (not_le.mpr hD) ((Nat.pow_le_pow_left (hp p p.property).two_le C).trans (hpw.trans hx))

theorem geoLaw_exact {D : ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (hD : D < 2 ^ C)
    {x : Exps P C} (hx : smoothPart x ≤ D) :
    geoLaw P C x = density P / smoothPart x := by
  rw [smoothPart_prod, Nat.cast_prod, density, ← prod_attach P]
  change _ = (∏ p : P, (1 - 1 / (p.val : ℝ))) / (∏ p : P, ((p.val ^ (x p).val : ℕ) : ℝ))
  rw [← prod_div_distrib]
  refine prod_congr rfl fun p _ => ?_
  simp only [geo, ite_eq_right (no_cap hp hD hx p).ne, div_pow, one_pow, Nat.cast_pow, mul_one_div]

/-- An exponential moment with an absolute explicit constant. The loss of a fixed
power of log Y relative to a sharper Euler product does not affect the tail argument. -/
theorem smooth_moment (hp : ∀ p ∈ P, Nat.Prime p) {s : ℝ}
    (hu : ∀ p ∈ P, (p : ℝ) ^ s ≤ 3/2) (C : ℕ) :
    (∑ x : Exps P C, geoLaw P C x * (smoothPart x : ℝ) ^ s) ≤
    Real.exp (6 * ∑ p ∈ P, 1 / (p : ℝ)) := by
  let g : (p : P) → Fin (C+1) → ℝ :=
    fun p e => geo (1 / (p.val : ℝ)) C e * ((p.val : ℝ) ^ s) ^ e.val
  have hg : ∀ x : Exps P C, geoLaw P C x * (smoothPart x : ℝ) ^ s = ∏ p : P, g p (x p) := by
    intro x
    rw [geoLaw, smoothPart_prod, cast_prod_rpow, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    simp only [g, Nat.cast_pow, Real.rpow_pow_comm (by positivity : (0:ℝ) ≤ p.val)]
  simp_rw [hg]
  rw [← Fintype.prod_sum, mul_sum, Real.exp_sum, ← prod_attach P]
  change _ ≤ ∏ p : P, Real.exp (6 * (1 / (p.val : ℝ)))
  apply prod_le_prod₀
  · exact fun p _ => sum_nonneg fun e _ => mul_nonneg
      (geo_nonneg (prime_rate (hp p p.property)) _ _) (by positivity)
  intro p _
  have h := prime_reciprocal (hp p p.property)
  exact geo_moment h.1 h.2 (by positivity) (hu p p.property) C

def tailBudget (P : Finset ℕ) (D : ℕ) (s : ℝ) : ℝ :=
  Real.exp (6 * ∑ p ∈ P, 1 / (p : ℝ)) / (D : ℝ) ^ s

theorem smooth_tail (hp : ∀ p ∈ P, Nat.Prime p) {s : ℝ} (hs : 0 ≤ s)
    (hu : ∀ p ∈ P, (p : ℝ) ^ s ≤ 3/2) (C : ℕ) {D : ℕ} (hd : 0 < D) :
    (∑ x : Exps P C with D < smoothPart x, geoLaw P C x) ≤ tailBudget P D s := by
  rw [tailBudget, le_div_iff₀ (by positivity), sum_mul]
  refine le_trans ?_ (smooth_moment hp hu C)
  rw [sum_filter]
  refine sum_le_sum fun x _ => ?_
  split
  · rename_i hx
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hx.le) hs)
      (geoLaw_nonneg hp x)
  · exact mul_nonneg (geoLaw_nonneg hp x) (by positivity)

end BeyondBox.SiftTuples
