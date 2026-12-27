module

public import BeyondBox.StructuredEnergy.Base
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Algebra.Field.ZMod

/-!
# Weighted multiplicative Parseval on a prime field
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

open scoped ComplexConjugate

variable {ι : Type*} {p : ℕ} [Fact p.Prime]

def transform (S : Finset ι) (v : ι → ZMod p) (r : ι → ℝ) (χ : DirichletCharacter ℂ p) :
    ℂ := ∑ i ∈ S, (r i : ℂ) * χ (v i)

private theorem square_expand (S : Finset ι) (v : ι → ZMod p) (r : ι → ℝ)
    (χ : DirichletCharacter ℂ p) :
    ((‖transform S v r χ‖ ^ 2 : ℝ) : ℂ) =
      ∑ w ∈ S ×ˢ S, ((r w.1 : ℂ) * r w.2) * (χ (v w.1)⁻¹ * χ (v w.2)) := by
  rw [Complex.ofReal_pow, ← Complex.conj_mul', transform, map_sum, sum_mul_sum, sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : conj (χ (v i)) = χ (v i)⁻¹ :=
    (MulChar.star_apply' χ (v i)).trans (MulChar.inv_apply' χ (v i))
  rw [map_mul, Complex.conj_ofReal, h]
  ring

theorem weighted_parseval {S : Finset ι} {v : ι → ZMod p} (r : ι → ℝ)
    (hv : ∀ i ∈ S, v i ≠ 0) :
    ∑ χ : DirichletCharacter ℂ p, ‖transform S v r χ‖ ^ 2 =
      (p.totient : ℝ) * ∑ w ∈ collisions S v, r w.1 * r w.2 := by
  apply Complex.ofReal_injective
  unfold collisions
  rw [sum_filter, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_natCast, mul_sum]
  simp_rw [square_expand]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  rw [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ
    (isUnit_iff_ne_zero.mpr (hv _ (mem_product.mp hw).1))]
  split <;> simp [mul_comm]

theorem set_parseval {W : Finset (ZMod p)} (hw : 0 ∉ W) :
    ∑ χ : DirichletCharacter ℂ p, ‖∑ u ∈ W, χ u‖ ^ 2 = (p.totient : ℝ) * W.card := by
  have hv : ∀ x ∈ W, id x ≠ 0 := by
    intro x hx he
    change x = 0 at he
    exact hw (he ▸ hx)
  have h := weighted_parseval (fun _ => 1) hv
  have hc : collisions W id = W.diag := by
    ext
    simp [collisions, mem_diag]
    grind
  rw [hc] at h
  simpa [transform] using h

omit [Fact p.Prime] in
theorem set_norm (W : Finset (ZMod p)) (χ : DirichletCharacter ℂ p) :
    ‖∑ u ∈ W, χ u‖ ≤ W.card := by
  apply (norm_sum_le _ _).trans
  simpa using sum_le_sum (s := W) fun u _ => DirichletCharacter.norm_le_one χ u

end BeyondBox.StructuredEnergy
