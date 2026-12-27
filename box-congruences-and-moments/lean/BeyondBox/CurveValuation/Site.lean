module

public import BeyondBox.CurveValuation.Universal

/-!
# Finite inputs for the uniform local bound
-/

@[expose] public section

noncomputable section

open Filter Finset BeyondBox.Size BeyondBox.FibreFamily BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.CurveValuation

open Geometric

variable {d N : ℕ} {γ : Fin 2 → ℝ} {ζ : ℝ}

/-- Data at one chosen divisor of the completed special fibre. No
operator, limit field, normalized curve or bound on the low image is part
of this record. -/
structure Site (d : ℕ) (γ : Fin 2 → ℝ) where
  K : Type
  [field : Field K]
  D : Scale K
  A : Subfield K
  z : K
  gauss : GaussField D A z
  m : ℕ
  b : ℕ
  r : K
  scaling : Root D A r m
  table : Raw scaling γ d b
  constant : table.OverBase
  prime : ℕ
  [charField : CharP K prime]
  isPrime : prime.Prime

attribute [instance] Site.field Site.charField

namespace Site

variable (S : Site d γ)

def Tested (M : ℕ) : Prop :=
  ∀ κ : Fin 2 → ℕ, 0 < κ 0 + κ 1 → (∀ j, κ j ≤ M) →
    ∃ p ∈ flags d κ, S.table.passes (flag p)

structure Fits (ζ : ℝ) (M : ℕ) : Prop where
  length : M ≤ S.m
  poles : M * S.b < S.m
  large : M < S.prime
  frozen : ζ * S.m ≤ S.table.l
  tested : S.Tested M

theorem Fits.weaken {S : Site d γ} {M L : ℕ} (h : S.Fits ζ M)
    (hl : L ≤ M) : S.Fits ζ L where
  length := hl.trans h.length
  poles := (Nat.mul_le_mul_right _ hl).trans_lt h.poles
  large := hl.trans_lt h.large
  frozen := h.frozen
  tested κ hp hk := h.tested κ hp fun j => (hk j).trans hl

end Site

def cutoff (d N i : ℕ) := d^(12*N)+2*N+i+1

structure Run (d N : ℕ) (γ : Fin 2 → ℝ) (ζ : ℝ) where
  site : ℕ → Site d γ
  bound : ∀ i, (site i).Fits ζ (cutoff d N i)
  branch : ∀ i, Branch ((site i).table.motion 0) d N
  positive : 0 < d
  denominator : 0 < N
  frozen : 0 < ζ
  strict : γ 0 + γ 1 < 1

namespace Run

variable (R : Run d N γ ζ)

def stream : Stream ℕ where
  l := Ultrafilter.of atTop
  F i := (R.site i).K
  D i := (R.site i).D

theorem eventually (n : ℕ) : ∀ᶠ i in R.stream.l, n ≤ i :=
  (eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)

theorem slope (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in R.stream.l, (R.site i).b * (1 / ((R.site i).m:ℝ)) ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / ε)
  filter_upwards [R.eventually n] with i hi
  have ht : n * (R.site i).b < (R.site i).m :=
    (Nat.mul_le_mul_right _ (show n ≤ cutoff d N i by unfold cutoff; omega)).trans_lt
      (R.bound i).poles
  have hg : (n:ℝ) * (R.site i).b < (R.site i).m := by exact_mod_cast ht
  have hm : 0 < ((R.site i).m:ℝ) := Nat.cast_pos.mpr (R.site i).scaling.positive
  rw [mul_one_div,div_le_iff₀ hm]
  have h := mul_lt_mul_of_pos_left hg hε
  have h' := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hn).le
    (Nat.cast_nonneg (α := ℝ) (R.site i).b)
  nlinarith

end Run

end BeyondBox.CurveValuation
