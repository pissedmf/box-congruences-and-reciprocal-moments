module

public import BeyondBox.SphereBands.Level
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.Order.SuccPred.ENat
public import Mathlib.RingTheory.KrullDimension.Field

/-!
# Dimension of the residual section of the three-sphere
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.SphereBands

open scoped ENat

variable {d : ℕ} {r : ℂ}

def cut (r : ℂ) (G : MvPolynomial (Fin d) ℚ) :=
  {x : Fin d → ℂ | x ∈ level (r^2) ∧ aeval x G = 0}

abbrev coordinates (S : Set (Fin d → ℂ)) := MvPolynomial (Fin d) ℂ ⧸ vanishingIdeal ℂ S

/-- Cutting the affine space by the sphere, then its irreducible
coordinate ring by a proper equation, drops the dimension twice. -/
theorem section_codim (hd : 3 ≤ d) (hr : r ≠ 0) {G : MvPolynomial (Fin d) ℚ}
    (hg : ∃ x ∈ level (r^2), aeval x G ≠ 0) :
    ringKrullDim (coordinates (cut r G)) + 1 + 1 ≤ (d : WithBot ℕ∞) := by
  let S := level (d := d) (r^2)
  let I := vanishingIdeal ℂ S
  let J := vanishingIdeal ℂ (cut r G)
  let H := MvPolynomial.map (algebraMap ℚ ℂ) G
  let Q : MvPolynomial (Fin d) ℂ := (∑ i, X i ^ 2) - C (r^2)
  have he (x : Fin d → ℂ) : eval x Q = (∑ i, x i ^ 2) - r^2 := by simp [Q]
  have hn : Q ≠ 0 := by
    intro h
    have h0 := he 0
    simp [h, hr] at h0
  have hq : Q ∈ I := by
    intro x hx
    rw [aeval_eq_eval, he, sub_eq_zero]
    exact hx
  have h1 := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hq)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  have hIJ : I ≤ J := vanishingIdeal_anti_mono (fun _ h => h.1)
  have he' (x : Fin d → ℂ) : aeval x H = aeval x G := by
    rw [aeval_eq_eval]
    exact eval_complex G x
  have hH : H ∈ J := fun x hx => (he' x).trans hx.2
  have hH' : H ∉ I := by
    obtain ⟨x, hx, h⟩ := hg
    exact fun hv => h ((he' x).symm.trans (hv x hx))
  let _ : I.IsPrime := Quadric.level_prime hd hr
  have hh : Ideal.Quotient.mk I H ≠ 0 := fun h => hH' (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have h2 := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hIJ)
    (Ideal.Quotient.factor_surjective hIJ) (mem_nonZeroDivisors_iff_ne_zero.mpr hh)
    (by rw [Ideal.Quotient.factor_mk]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hH)
  exact (add_le_add h2 (le_refl (1 : WithBot ℕ∞))).trans h1

/-- A four-dimensional band piece has a supporting section of Krull
dimension at most two. Empty sections are permitted. -/
theorem section_dimension (hr : r ≠ 0) {G : MvPolynomial (Fin 4) ℚ}
    (hg : ∃ x ∈ level (r^2), aeval x G ≠ 0) :
    ringKrullDim (coordinates (cut r G)) ≤ 2 := by
  have h := section_codim (by decide) hr hg
  by_contra! hn
  have h2 : ((2 : ℕ) : WithBot ℕ∞) + 1 ≤ ringKrullDim (coordinates (cut r G)) :=
    ENat.WithBot.add_one_le_iff.mpr (by simpa using hn)
  have hm := add_le_add h2 (le_refl (1 : WithBot ℕ∞))
  have hb := (add_le_add hm (le_refl (1 : WithBot ℕ∞))).trans h
  norm_num at hb

def SupportedSurface (r : ℂ) (D : ℕ) (A : Finset (Fin 4 → ℤ)) : Prop :=
  ∃ G : MvPolynomial (Fin 4) ℚ, G.totalDegree ≤ D ∧
    (∃ x ∈ level (r^2), aeval x G ≠ 0) ∧ ringKrullDim (coordinates (cut r G)) ≤ 2 ∧
    ∀ x ∈ A, (fun i => (x i : ℂ)) ∈ cut r G

theorem HasEquation.surface {A : Finset (Fin 4 → ℤ)} {D : ℕ} {R : ℝ}
    (hr : (R : ℂ) ≠ 0) (hs : ∀ x ∈ A, OnSphere R x)
    (h : HasEquation A (level ((R : ℂ)^2)) D) : SupportedSurface (R : ℂ) D A := by
  obtain ⟨G, hd, hp, he⟩ := h
  refine ⟨G, hd, hp, section_dimension hr hp, ?_⟩
  intro x hx
  constructor
  · change (∑ i, (x i : ℂ)^2) = (R : ℂ)^2
    have hh := hs x hx
    unfold OnSphere at hh
    simpa using congrArg Complex.ofReal hh
  have hv := cast_eval G (fun i => (x i : ℚ))
  rw [he x hx] at hv
  simpa using hv.symm

end BeyondBox.SphereBands
