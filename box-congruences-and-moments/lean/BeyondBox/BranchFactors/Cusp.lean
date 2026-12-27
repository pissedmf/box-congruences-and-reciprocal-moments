module

public import BeyondBox.BranchFactors.Factors
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Controlling the complementary branch form near real cusps
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.BranchFactors

namespace BranchData

variable {ι : Type*} [Fintype ι] {m B : ℕ} (A : BranchData ι m B)
    {f : ι → ℕ} {c : ι → ℝ} {h : ℝ}

def areaCost (c : ι → ℝ) := ∏ i, c i ^ (m - (A.cycle i).index)

def upperCost (c : ι → ℝ) := ∏ i, c i ^ (A.cycle i).index

theorem complement_le (hh : 0 < h) (_hc : ∀ i, 0 < c i)
    (hf : ∀ i, (f i : ℝ) ≤ c i * h ^ A.degree i) :
    h ^ B * (A.complement f : ℝ) ≤ A.areaCost c * (h ^ A.r) ^ m := by
  have hw : h ^ B = ∏ i, h ^ (A.degree i * (A.cycle i).index) :=
    (congrArg (fun n : ℕ => h ^ n) A.riemannHurwitz.symm).trans (prod_pow_eq_pow_sum _ _ _).symm
  have hr : h ^ A.r = ∏ i, h ^ A.degree i := (prod_pow_eq_pow_sum _ _ _).symm
  rw [hw,hr,areaCost,complement,Nat.cast_prod,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod₀ (fun i _ => by positivity)
  intro i _
  rw [Nat.cast_pow,pow_mul]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (hf i) _) (by positivity)).trans_eq ?_
  rw [mul_pow,mul_left_comm,← pow_add,Nat.add_sub_of_le (A.cycle i).index_lt.le]

theorem upper_le
    (hf : ∀ i, (f i : ℝ) ≤ c i * h ^ A.degree i) :
    (A.delta f : ℝ) ≤ A.upperCost c * h ^ B := by
  have hw : h ^ B = ∏ i, h ^ (A.degree i * (A.cycle i).index) :=
    (congrArg (fun n : ℕ => h ^ n) A.riemannHurwitz.symm).trans (prod_pow_eq_pow_sum _ _ _).symm
  rw [hw,upperCost,delta,Nat.cast_prod,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  rw [Nat.cast_pow,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hf i) _

theorem Q_le {D Z : ℕ} (hf : ∀ i, 0 < f i) (hd : 0 < D)
    (hz : 0 < Z) (hg : ∀ p : ℕ, p.Prime → ¬p ∣ Z → A.Good f (D.factorization p) p) :
    (A.delta f : ℝ) / D ≤ ((Z:ℝ) * repeats (∏ i, f i)) ^ m := by
  have hk := repeats_pos (show 0 < ∏ i, f i from prod_pos fun _ _ => hf _)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < D),mul_comm _ (D:ℝ)]
  exact_mod_cast Nat.le_of_dvd (by positivity) (A.loss_dvd hf hd hz hg)

theorem discr_lower {D Z : ℕ} (hf : ∀ i, 0 < f i) (hd : 0 < D)
    (hz : 0 < Z) (hg : ∀ p : ℕ, p.Prime → ¬p ∣ Z → A.Good f (D.factorization p) p)
    (hh : 0 < h) (hc : ∀ i, 0 < c i) (hu : ∀ i, (f i : ℝ) ≤ c i * h ^ A.degree i) :
    h ^ B ≤ A.areaCost c * (Z:ℝ)^m * D *
      (h ^ A.r / (radical (∏ i, f i) : ℝ)) ^ m := by
  let F := ∏ i, f i
  have hr := radical_pos F
  have hk := repeats_pos (show 0 < F from prod_pos fun _ _ => hf _)
  have hx : (A.delta f : ℝ) ≤ D * ((Z:ℝ) * repeats F)^m := by
    exact_mod_cast Nat.le_of_dvd (by positivity) (A.loss_dvd hf hd hz hg)
  have he : (repeats F : ℝ)^m * (radical F : ℝ)^m =
      (A.delta f : ℝ) * A.complement f := by
    rw [← mul_pow]
    exact_mod_cast (congrArg (· ^ m) (repeats_mul F)).trans (A.complementary f)
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (repeats F : ℝ)^m by positivity)
  calc
    _ = h ^ B * ((repeats F : ℝ)^m * (radical F:ℝ)^m) := by ring
    _ = (A.delta f : ℝ) * (h ^ B * A.complement f) := by rw [he]; ring
    _ ≤ (D * ((Z:ℝ) * repeats F)^m) * (A.areaCost c * (h ^ A.r)^m) :=
      mul_le_mul hx (A.complement_le hh hc hu) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; ring

end BranchData

end BeyondBox.BranchFactors
