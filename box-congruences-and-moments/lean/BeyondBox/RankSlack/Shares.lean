module

public import BeyondBox.RankSlack.Form
public import BeyondBox.RankStrata.Data

/-!
# Allocation of a divisibility mass among equal-area classes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RankSlack

open BeyondBox.GranvilleCount BeyondBox.TwistParameters

open Polynomial BeyondBox.RankStrata

variable {f : ℤ[X]} {n m k : ℕ}

def classes (f : ℤ[X]) (n m k : ℕ) [NeZero (modulus m k)] :=
  primitiveClasses (modulus m k) (rule .all (formZ f n) m k)

variable [NeZero (modulus m k)]

/-- In the slack case every admissible class has exactly the same real
area. Equal allocation of each aggregate stratum is sufficient here. -/
def share (M : Mass f n) (m k : ℕ) [NeZero (modulus m k)] (t : ℕ) :=
  (if m*k ∣ t then M.mass t else 0) * ((classes f n m k).card:ℝ)⁻¹

lemma classes_sum (M : Mass f n) (he : m*k ≠ 0) :
    HasSum (fun t => if m*k ∣ t then M.mass t else 0)
      (((classes f n m k).card:ℝ) * Plane.residueMass (modulus m k)) := by
  have h := M.distribution m k he
  rw [residue_mass]
  rw [planeDensity_eq he .all,planeMass] at h
  unfold classes
  convert h using 1
  ring

lemma share_sum (M : Mass f n) (he : m*k ≠ 0)
    {i : Residue (modulus m k)} (hi : i ∈ classes f n m k) :
    HasSum (share M m k) (Plane.residueMass (modulus m k)) := by
  have hn : (0:ℝ) < (classes f n m k).card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)
  have h := (classes_sum M he).mul_right ((classes f n m k).card:ℝ)⁻¹
  rw [mul_right_comm,mul_inv_cancel₀ hn.ne',one_mul] at h
  exact h

lemma share_integral (M : Mass f n) (he : m*k ≠ 0) (A : ℝ) (t : ℕ) :
    (if m*k ∣ t then M.mass t * A else 0) =
    ∑ _ ∈ classes f n m k, A * share M m k t := by
  rw [sum_const,nsmul_eq_mul,share]
  rcases eq_or_ne (classes f n m k).card 0 with hn | hn
  · have h := classes_sum M he
    have hb := h.summable.le_tsum t (fun u _ => by
      split
      · exact M.nonneg u
      · exact le_rfl)
    rw [h.tsum_eq,hn,Nat.cast_zero,zero_mul] at hb
    by_cases ht : m*k ∣ t
    · rw [ite_eq_left ht] at hb
      simp [hn,le_antisymm hb (M.nonneg t)]
    · simp [ht,hn]
  · have h : ((classes f n m k).card:ℝ) ≠ 0 := by exact_mod_cast hn
    split
    · field_simp
    · simp

lemma classes_card {L C : ℝ} (hc : 16 ≤ C) (hl : 1 ≤ L) (he : (m,k) ∈ cuts L) :
    ((classes f n m k).card:ℝ) ≤ C * L ^ (8:ℝ) := by
  have hq : (classes f n m k).card ≤ modulus m k * modulus m k := by
    simpa only [Residue,Fintype.card_prod,ZMod.card] using card_le_univ (classes f n m k)
  have hp := one_pos.trans_le hl
  obtain ⟨hm,hk⟩ := mem_product.mp he
  have hu : (m:ℝ) ≤ L := (Nat.cast_le.mpr (mem_Icc.mp hm).2).trans (Nat.floor_le hp.le)
  have hv : (k:ℝ) ≤ L := (Nat.cast_le.mpr (mem_Icc.mp hk).2).trans (Nat.floor_le hp.le)
  refine (Nat.cast_le.mpr hq).trans ?_
  rw [modulus]
  push_cast
  calc
    _ ≤ 4*(L*L)^2 * (4*(L*L)^2) := by gcongr
    _ = 16 * L ^ (8:ℝ) := by rw [Real.rpow_ofNat]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

end BeyondBox.RankSlack
