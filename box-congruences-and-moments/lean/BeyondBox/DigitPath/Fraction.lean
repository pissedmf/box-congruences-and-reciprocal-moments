module

public import BeyondBox.DigitPath.Shared
public import BeyondBox.ApproxPath.Tests

/-!
# Rational reduction of the six signed dilates
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


open BeyondBox.ApproxPath

variable {A : Law} {f : ℕ → ℕ} {j : ℤ}

theorem sign_info (hj : j ∈ signs) : j ≠ 0 ∧ j.natAbs ≤ 4 := by
  simp only [signs,mem_insert,mem_singleton] at hj
  omega

theorem den_dilate (hj : j ∈ signs) (r : ℚ) :
    (j*r:ℚ).den ≤ r.den ∧ r.den ≤ 4*(j*r:ℚ).den := by
  have hj' : (j:ℚ) ≠ 0 := by exact_mod_cast (sign_info hj).1
  have h₁ := Rat.mul_den_dvd (j:ℚ) r
  have h₂ := Rat.mul_den_dvd (j:ℚ)⁻¹ (j*r)
  rw [inv_mul_cancel_left₀ hj'] at h₂
  have he : ((j:ℚ)⁻¹).den ∣ j.natAbs := by
    have hh := Rat.den_dvd 1 j
    rw [show Rat.divInt 1 j = (j:ℚ)⁻¹ by simp [Rat.divInt_eq_div]] at hh
    obtain ⟨k,hk⟩ := hh
    exact ⟨k.natAbs,by simpa [Int.natAbs_mul] using congrArg Int.natAbs hk⟩
  refine ⟨Nat.le_of_dvd r.den_pos (by simpa using h₁),?_⟩
  have h₃ : 0 < j.natAbs := Int.natAbs_pos.mpr (sign_info hj).1
  exact (Nat.le_of_dvd (Nat.mul_pos ((j:ℚ)⁻¹).den_pos (j*r:ℚ).den_pos) h₂).trans
    (Nat.mul_le_mul_right _ ((Nat.le_of_dvd h₃ he).trans (sign_info hj).2))

def residue (u : ℚ) : ℕ := (u.num % u.den).toNat

theorem residue_eq (u : ℚ) : (residue u:ℤ) = u.num % u.den := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast u.den_pos.ne'))

theorem residue_lt (u : ℚ) : residue u < u.den := by
  have hp : 0 < (u.den:ℤ) := by exact_mod_cast u.den_pos
  have he : (residue u:ℤ) < u.den := by rw [residue_eq]; exact Int.emod_lt_of_pos _ hp
  exact_mod_cast he

theorem residue_coprime (u : ℚ) : (residue u).Coprime u.den := by
  have hp : IsCoprime u.num (u.den:ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by
    change u.num.natAbs.gcd ((u.den:ℤ).natAbs) = 1
    rw [Int.natAbs_natCast]
    exact u.reduced)
  have ht : IsCoprime (residue u:ℤ) (u.den:ℤ) := by
    rw [residue_eq,Int.emod_def]
    obtain ⟨a,b,h⟩ := hp
    exact ⟨a,b+a*(u.num/u.den),by linear_combination h⟩
  have h := Int.isCoprime_iff_gcd_eq_one.mp ht
  change ((residue u:ℤ).natAbs).gcd ((u.den:ℤ).natAbs) = 1 at h
  simpa using h

theorem split_integer (u : ℚ) :
    (u:ℝ) = (residue u:ℝ)/u.den + ((u.num/u.den:ℤ):ℝ) := by
  have hp : 0 < (u.den:ℝ) := by exact_mod_cast u.den_pos
  have he : (residue u:ℤ) + u.den * (u.num/u.den) = u.num := by
    rw [residue_eq,Int.emod_def]
    ring
  have he' := congrArg (Int.cast (R:=ℝ)) he
  push_cast at he'
  rw [Rat.cast_def]
  field_simp
  linarith

theorem Law.Valid.rat_unit (hf : A.Valid f) (n : ℕ) : (rat f n:ℝ) ∈ Set.Icc 0 1 := by
  have hh : closedCell (cf f n) ⊆ closedCell start := by
    induction n with
    | zero => exact Set.Subset.rfl
    | succ n ih => exact (closed_nested (cf_sound hf n) (mem_Icc.mp (hf n)).1).trans ih
  have he : (rat f n:ℝ) ∈ closedCell start :=
    hh ⟨0,Set.left_mem_Icc.mpr zero_le_one,chart_zero _⟩
  obtain ⟨x,hx,he⟩ := he
  rw [← he]
  simpa [chart,start] using hx

theorem shift_bound (hj : j ∈ signs) {r : ℚ} (hr : (r:ℝ) ∈ Set.Icc 0 1) :
    (j*r:ℚ).num / (j*r:ℚ).den ∈ Icc (-5:ℤ) 5 := by
  let u := (j*r:ℚ)
  have hv : |(u:ℝ)| ≤ 4 := by
    change |((j*r:ℚ):ℝ)| ≤ 4
    rw [Rat.cast_mul,Rat.cast_intCast,abs_mul,abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hr.2).trans
      (by exact_mod_cast (show |j| ≤ 4 by have := (sign_info hj).2; rw [abs_le]; omega))
  have h₁ : (residue u:ℝ)/u.den < 1 := (div_lt_one (by exact_mod_cast u.den_pos)).mpr
    (by exact_mod_cast residue_lt u)
  have h₂ : 0 ≤ (residue u:ℝ)/u.den := by positivity
  have hh := abs_le.mp hv
  have he := split_integer u
  have hu : (-5:ℝ) ≤ ((u.num/u.den:ℤ):ℝ) ∧ ((u.num/u.den:ℤ):ℝ) ≤ 5 :=
    ⟨by linarith,by linarith⟩
  exact mem_Icc.mpr (by exact_mod_cast hu)

end BeyondBox.DigitPath
