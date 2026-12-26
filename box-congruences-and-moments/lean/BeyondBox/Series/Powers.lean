module

public import BoxMoments.Cluster.Filtration
public import BoxMoments.Scaling.Residue

/-!
# A coefficient bound from one common denominator

The formal argument keeps the same denominator after removing a
constant term and dividing by X. It requires no analytic convergence.
-/

@[expose] public section

noncomputable section

open Finset PowerSeries BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Series

variable {F : Type*} [Field F] {D : Scale F} {x y B : F⟦X⟧} {a b c q r : ℝ}

def High (D : Scale F) (x : F⟦X⟧) (q : ℝ) : Prop := D.series.high x q

def Powers (D : Scale F) (B x : F⟦X⟧) (b q : ℝ) : Prop :=
  ∀ n : ℕ, High D (B*x^n) (b+n*q)

theorem Powers.constant (h : Powers D B x b q) (hc : D.Exact (constantCoeff B) c) :
    D.high (constantCoeff x) q := by
  by_contra hn
  have hx : constantCoeff x ≠ 0 := by
    intro hz
    rw [hz] at hn
    exact hn (D.zero _)
  obtain ⟨t,ht,hi⟩ := D.dual hn
  obtain ⟨n,hn'⟩ := exists_nat_gt ((c-b)/(q-t))
  have he := (div_lt_iff₀ (sub_pos.mpr ht)).mp hn'
  have hh : D.high (coeff 0 (B*x^n)) (b+n*q) := h n 0
  rw [coeff_zero_eq_constantCoeff,map_mul,map_pow] at hh
  have hu := D.mul hh (D.pow n hi)
  rw [mul_assoc,← mul_pow,mul_inv_cancel₀ hx,one_pow,mul_one] at hu
  linarith [hc.bound hu]

theorem Powers.sub (h : Powers D B x b q) (hy : High D y q) (n k : ℕ) :
    High D (B*x^k*(x-y)^n) (b+((n:ℝ)+k)*q) := by
  induction n generalizing k with
  | zero => simpa using h k
  | succ n ih =>
    have h₁ := ih (k+1)
    have h₂ := D.series.mul (ih k) hy
    rw [pow_succ,show B*x^k*((x-y)^n*(x-y)) =
      B*x^(k+1)*(x-y)^n - B*x^k*(x-y)^n*y by ring]
    rw [Nat.cast_succ]
    apply D.series.sub
    · exact D.series.lower h₁ (by rw [Nat.cast_succ]; linarith)
    exact D.series.lower h₂ (by linarith)

def tail (x : F⟦X⟧) := PowerSeries.mk fun i => coeff (i+1) x

theorem Powers.tail (h : Powers D B x b q) (hc : D.Exact (constantCoeff B) c) :
    Powers D B (Series.tail x) b q := by
  have he : x - C (constantCoeff x) = Series.tail x * X :=
    sub_eq_iff_eq_add.mpr (eq_shift_mul_X_add_const x)
  intro n i
  have h₀ := h.sub (y := C (constantCoeff x)) (D.constant (h.constant hc)) n 0
  rw [pow_zero,mul_one,Nat.cast_zero,add_zero,he,mul_pow,← mul_assoc] at h₀
  have ht : D.high (coeff (i+n) ((B * Series.tail x ^ n)*X^n)) _ := h₀ (i+n)
  rwa [coeff_mul_X_pow] at ht

theorem Powers.bounded (h : Powers D B x b q) (hc : D.Exact (constantCoeff B) c) :
    High D x q := by
  intro n
  induction n generalizing x with
  | zero => rw [coeff_zero_eq_constantCoeff]; exact h.constant hc
  | succ n ih =>
    have he := ih (h.tail hc)
    rwa [Series.tail,coeff_mk] at he

end BeyondBox.Series
