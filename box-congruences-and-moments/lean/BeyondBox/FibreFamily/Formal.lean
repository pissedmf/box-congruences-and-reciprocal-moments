module

public import BeyondBox.FibreFamily.Congruence
public import BeyondBox.FibreFamily.Fixed

/-!
# Pole-cleared formal contact before any polynomial truncation
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K k : Type} [Field K] [Field k] {D : Scale K} {A : Subfield K}
  {r : K} {m b d n : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m}

namespace Motion

variable {α : ℝ} (M : Motion R α)

def initial : K[X] := ∑ i ∈ M.table.support,
  C ((r^min (i*R.den) M.cap)⁻¹ * M.table.coeff i) * X^i

theorem recover (i : ℕ) :
    M.table.coeff i = r^min (i*R.den) M.cap * M.initial.coeff i := by
  rw [initial,finsetSum_coeff,sum_eq_single i]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl,mul_inv_cancel_left₀ (pow_ne_zero _ R.value.nz)]
  · intro j _ hj
    rw [coeff_C_mul_X_pow,ite_eq_right hj.symm]
  intro hi
  simp [notMem_support_iff.mp hi]

end Motion

/-- The unfrozen inputs are the cleared equation and the cleared base
point, both over the common field of constants. -/
structure Formal (R : Root D A r m) (γ : Fin 2 → ℝ) (d b : ℕ) (k : Type) [Field k] where
  l : ℕ
  freeze : d*b < l
  short : l ≤ m
  embed : k →+* K
  constant : ∀ a, Constant D A (embed a)
  equation : Plane (PowerSeries k)
  total : equation.totalDegree ≤ d
  pole : ∀ e, PowerSeries.X^((d-(e 0+e 1))*b) ∣ equation.coeff e
  base : Fin 2 → PowerSeries k
  motion : ∀ j, Motion R (γ j)
  starts : ∀ j, X^l ∣ (motion j).table
  witness : ∃ j, ¬ PowerSeries.X^((d+1)*b+1) ∣
    MvPolynomial.eval₂Hom (PowerSeries.map embed) (fun i => PowerSeries.map embed (base i))
      (MvPolynomial.pderiv j equation)
  order : PowerSeries.X^(m+(d+1)*b) ∣ MvPolynomial.eval₂Hom (PowerSeries.map embed)
    (fun i => PowerSeries.map embed (base i) +
      PowerSeries.X^b * ((motion i).initial : PowerSeries K)) equation

namespace Formal

variable (T : Formal R γ d b k)

def part (n : ℕ) (f : PowerSeries k) :=
  (PowerSeries.trunc (n+1) f).map T.embed

theorem original (n : ℕ) (f : PowerSeries k) : Original D A (T.part n f) := by
  constructor
  intro i
  rw [part,coeff_map]
  exact T.constant _

def basePart (i : Fin 2) := T.part (b+2*m) (T.base i)

def bound (d b m : ℕ) (e : Fin 2 →₀ ℕ) := (d-(e 0+e 1))*b + (b+2*m)

def term (e : Fin 2 →₀ ℕ) : fixed r :=
  ⟨T.part (bound d b m e) (T.equation.coeff e),(T.original _ _).fixed_mem⟩

def plane : Plane (fixed r) :=
  ∑ e ∈ T.equation.support, MvPolynomial.monomial e (T.term e)

theorem coeff (e : Fin 2 →₀ ℕ) : T.plane.coeff e = T.term e := by
  rw [plane,MvPolynomial.coeff_sum,sum_eq_single e]
  · rw [MvPolynomial.coeff_monomial,ite_eq_left rfl]
  · intro a _ ha
    rw [MvPolynomial.coeff_monomial,ite_eq_right ha.symm]
  intro he
  rw [MvPolynomial.coeff_monomial,ite_eq_left rfl]
  apply Subtype.ext
  change T.part (bound d b m e) (T.equation.coeff e) = (0 : K[X])
  rw [part,MvPolynomial.notMem_support_iff.mp he,map_zero,Polynomial.map_zero]

theorem degree : T.plane.totalDegree ≤ d := by
  apply le_trans _ T.total
  apply Finset.sup_mono
  intro e he
  by_contra hn
  apply MvPolynomial.mem_support_iff.mp he
  rw [T.coeff]
  apply Subtype.ext
  change T.part (bound d b m e) (T.equation.coeff e) = (0 : K[X])
  rw [part,MvPolynomial.notMem_support_iff.mp hn,map_zero,Polynomial.map_zero]

end Formal

end BeyondBox.FibreFamily
