module

public import BeyondBox.SymmetricCover.Sheets
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# The deck generators and the conductor identity
-/

@[expose] public section

noncomputable section

open Function
open scoped Classical

namespace BeyondBox.SymmetricCover

variable {K : Type*} [Field K] {a x : K}

theorem Ordered.cycle {r s w : K} (h : Ordered a (r,s,w)) : Ordered a (s,w,r) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h.1
  · linear_combination h.2.1
  · linear_combination h.2.2

theorem Ordered.swap {r s w : K} (h : Ordered a (r,s,w)) : Ordered a (r,w,s) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h.1
  · linear_combination h.2.1
  · linear_combination h.2.2

private theorem numerator_ne (ha : a ≠ 0) (h : fibre a x) : x ^ 2 + x + 1 ≠ 0 := by
  obtain ⟨hx, hx', he⟩ := h
  intro e
  have hn := mul_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hx)) (pow_ne_zero 2 hx')
  rw [← he, e] at hn
  norm_num at hn

theorem rotation (ha : a ≠ 0) (h : fibre a x) :
    fibre a (-1 / (x + 1)) ∧ rootTriple (-1 / (x + 1)) =
      ((rootTriple x).2.1, (rootTriple x).2.2, (rootTriple x).1) := by
  have he := (rootTriple_ordered h).cycle
  have hn := numerator_ne ha h
  have hx := h.1
  have hx' := h.2.1
  have e : (rootTriple x).2.2 / (rootTriple x).1 = -1 / (x + 1) := by
    dsimp only [rootTriple]
    have hn' : x * (x + 1) + 1 ≠ 0 := by rwa [show x * (x + 1) + 1 = x ^ 2 + x + 1 by ring]
    field_simp
  rw [← e]
  exact ⟨quotient_fibre ha he, rootTriple_quotient ha he⟩

theorem reflection (ha : a ≠ 0) (h : fibre a x) :
    fibre a (1 / x) ∧ rootTriple (1 / x) =
      ((rootTriple x).1, (rootTriple x).2.2, (rootTriple x).2.1) := by
  have he := (rootTriple_ordered h).swap
  have hn := numerator_ne ha h
  have hx := h.1
  have hx' := h.2.1
  have e : (rootTriple x).2.2 / (rootTriple x).2.1 = 1 / x := by
    dsimp only [rootTriple]
    have hn' : x * (x + 1) + 1 ≠ 0 := by rwa [show x * (x + 1) + 1 = x ^ 2 + x + 1 by ring]
    field_simp
  rw [← e]
  exact ⟨quotient_fibre ha he, rootTriple_quotient ha he⟩

abbrev S3 := Equiv.Perm (Fin 3)

def regularTrace (e : S3) : ℚ :=
  if e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 2 then 6 else 0

def cubicTrace (e : S3) : ℚ :=
  (if e 0 = 0 then 1 else 0) + (if e 1 = 1 then 1 else 0) + (if e 2 = 2 then 1 else 0)

def orientationTrace (e : S3) : ℚ := if e 1 = e 0 + 1 then 2 else 0

theorem trace_identity (e : S3) :
    regularTrace e = 2 * cubicTrace e + orientationTrace e - 2 := by
  have h₁ : e 0 ≠ e 1 := e.injective.ne (by decide)
  have h₂ : e 0 ≠ e 2 := e.injective.ne (by decide)
  have h₃ : e 1 ≠ e 2 := e.injective.ne (by decide)
  unfold regularTrace cubicTrace orientationTrace
  generalize e 0 = i, e 1 = j, e 2 = k at *
  revert h₁ h₂ h₃
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [Fin.ext_iff, Fin.val_add]

/-- Arbitrary restriction to the local image, followed by any additive
conductor functional annihilating the trivial representation. -/
theorem artin_relation {G : Type*} (r : G → S3) (C : (G → ℚ) →+ ℚ)
    (hC : C (fun _ => 1) = 0) : C (regularTrace ∘ r) =
      2 * C (cubicTrace ∘ r) + C (orientationTrace ∘ r) := by
  have h : regularTrace ∘ r = (cubicTrace ∘ r) + (cubicTrace ∘ r) +
      (orientationTrace ∘ r) - ((fun _ => (1 : ℚ)) + (fun _ => 1)) := by
    funext g
    simp only [Pi.add_apply, Pi.sub_apply, comp_apply, trace_identity]
    ring
  rw [h, map_sub, map_add, map_add, map_add, hC]
  ring

end BeyondBox.SymmetricCover
