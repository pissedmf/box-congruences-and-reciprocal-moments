module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.PrimeFin

/-!
# Weighted discrepancies and counting rational contacts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

variable {n k t a e : ℕ}

/-- Two blocks of weight one and one of weight three. -/
def weight (k : ℕ) (i : Fin (3*k)) : ℕ :=
  if (finProdFinEquiv.symm i : Fin 3 × Fin k).1 = 2 then 3 else 1

theorem weight_pos (k : ℕ) (i : Fin (3*k)) : 1 ≤ weight k i := by
  unfold weight
  split <;> decide

theorem weight_sum (k : ℕ) : ∑ i, weight k i = 5*k := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := k)), Fintype.sum_prod_type]
  simp only [weight, Equiv.symm_apply_apply, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  simp [Fin.sum_univ_succ]
  ring

/-- Along a divisor, the only possible loss in a determinant term is the
one derivative taken in the normal direction. -/
theorem normal_differential {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (π : R) (M : Matrix ι ι R) (normal : ι) (v : ι → ℕ)
    (h : ∀ i j, π^(v i - if j = normal then 1 else 0) ∣ M i j) :
    π^((∑ i, v i)-1) ∣ M.det := by
  rw [Matrix.det_apply']
  refine dvd_sum fun σ _ => dvd_mul_of_dvd_right ?_ _
  let u (j : ι) := v (σ j) - if j = normal then 1 else 0
  have hsum : ∑ i, v i ≤ (∑ j, u j) + 1 := by
    calc
      _ = ∑ j, v (σ j) := (Equiv.sum_comp σ v).symm
      _ ≤ ∑ j, (u j + if j = normal then 1 else 0) :=
        sum_le_sum fun j _ => by unfold u; omega
      _ = _ := by simp [sum_add_distrib]
  refine dvd_trans (pow_dvd_pow π (show (∑ i, v i)-1 ≤ ∑ j, u j by omega)) ?_
  rw [← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ fun j _ => h _ _

/-- Local coordinates in a chart on a principalization. The first block
is the reference point. Each remaining row represents one unpowered
difference. The number `e` is the order of the Jacobian. -/
def DivisorChart (w : Fin n → ℕ) (t a e : ℕ) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (π : R)
    (M : Matrix (Fin (t+1) × Fin n) (Fin (t+1) × Fin n) R)
    (normal : Fin (t+1) × Fin n) (v : Fin (t+1) × Fin n → ℕ),
    (∀ i j, π^(v i - if j = normal then 1 else 0) ∣ M i j) ∧
    (∀ r : ℕ, π^r ∣ M.det → r ≤ e) ∧
    ∀ (j : Fin t) (i : Fin n), w i * a ≤ 3 * v (j.succ,i)

theorem discrepancy {w : Fin n → ℕ} {d : ℕ} (hw : ∑ i, w i = d)
    (ha : 0 < a) (h : DivisorChart w t a e) :
    (d*t - 3) * a ≤ 3 * e := by
  obtain ⟨R,inst,π,M,normal,v,hd,hj,hv⟩ := h
  have hm := hj _ (normal_differential π M normal v hd)
  have hsum : d*t*a ≤ 3 * (∑ z, v z) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_succ, mul_add]
    refine le_add_left ?_
    calc
      _ = ∑ _ : Fin t, ∑ i, w i * a := by
        simp only [← sum_mul, hw, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        ring
      _ ≤ ∑ j : Fin t, ∑ i, 3 * v (j.succ,i) :=
        sum_le_sum fun j _ => sum_le_sum fun i _ => hv j i
      _ = _ := by simp only [mul_sum]
  rw [Nat.sub_mul]
  omega

/-- Contact with the ideal of order at least three removes the denominator
in the discrepancy coefficient. -/
theorem contact_discrepancy {w : Fin n → ℕ} {d : ℕ} (hw : ∑ i, w i = d)
    {ι : Type*} [Fintype ι] (a e m : ι → ℕ)
    (hc : ∀ i, 0 < a i ∧ DivisorChart w t (a i) (e i))
    (ht : 3 ≤ ∑ i, a i * m i) :
    d*t - 3 ≤ ∑ i, e i * m i := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3)
  calc
    _ ≤ (∑ i, a i * m i) * (d*t-3) := Nat.mul_le_mul_right _ ht
    _ = ∑ i, (d*t-3) * a i * m i := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ i, (3 * e i) * m i := sum_le_sum fun i _ =>
      Nat.mul_le_mul_right _ (discrepancy hw (hc i).1 (hc i).2)
    _ = _ := by simp only [mul_sum, mul_assoc]

end BeyondBox.WeightedDiagonal

namespace BeyondBox.WeightedDiagonal

/-- The radical of an absolute norm. -/
def rad (N : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p

theorem rad_pos (N : ℕ) : 0 < rad N :=
  prod_pos fun _ hp => (Nat.mem_primeFactors.mp hp).1.pos

theorem log_rad (N : ℕ) :
    Real.log (rad N) = ∑ p ∈ N.primeFactors, Real.log p := by
  rw [rad, Nat.cast_prod, Real.log_prod]
  exact fun p hp => Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero

/-- A contact at a rational prime is charged only once, even if several
embeddings of several coordinates meet the boundary. -/
theorem contacts_le {s : ℕ} (x : Fin s → ℕ) (hx : ∀ i, 0 < x i)
    (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime)
    (hc : ∀ p ∈ T, ∃ i, p ∣ x i) :
    (∑ p ∈ T, Real.log p) ≤ ∑ i, Real.log (rad (x i)) := by
  calc
    _ ≤ ∑ p ∈ T, ∑ i, if p ∣ x i then Real.log p else 0 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨i,hi⟩ := hc p hp
      refine le_trans ?_ (single_le_sum (f := fun j => if p ∣ x j then Real.log p else 0)
        (fun j _ => by split <;> positivity) (mem_univ i))
      simp [hi]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter, log_rad]
      exact sum_le_sum_of_subset_of_nonneg (fun p h => Nat.mem_primeFactors.mpr
        ⟨ht p (mem_filter.mp h).1,(mem_filter.mp h).2,(hx i).ne'⟩)
        (fun p _ _ => Real.log_natCast_nonneg p)

end BeyondBox.WeightedDiagonal
