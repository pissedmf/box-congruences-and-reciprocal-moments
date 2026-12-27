module

public import BeyondBox.FieldParameters.Digits
public import Mathlib.MeasureTheory.Measure.Real

/-!
# One-prime residue maps and valuation data
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open MeasureTheory

abbrev Digit (p : Nat.Primes) (e : ℕ) := Fin (p.val ^ e) × Fin (p.val ^ e)

def unitDigit (p : Nat.Primes) {e : ℕ} (z : Digit p e) : Prop :=
  ¬ ((p.val:ℤ) ∣ z.1.val ∧ (p.val:ℤ) ∣ z.2.val)

def overhead (b : ℕ) (p : Nat.Primes) := max 2 (b.factorization p.val)

/-- The one-prime arithmetic input. The function h denotes the valuation
of the reduced branch form, v the valuation of the weighted branch form,
and d the specialization discriminant exponent. Primitive vectors on the
branch divisor itself are omitted. At a good prime the overhead is two.
At bad primes any fixed extra precision may be put in b. -/
structure Residue {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (p : Nat.Primes) (m b : ℕ) (C : ℝ) where
  point : Y
  key : (e : ℕ) → Y → Digit p e
  coherent : ∀ {e f}, e ≤ f → ∀ y z, key f y = key f z → key e y = key e z
  measurable : ∀ e z, MeasurableSet {y | key e y = z}
  prim : ∀ e, 0 < e → ∀ y, unitDigit p (key e y)
  mass : ∀ e, 0 < e → ∀ z : Digit p e, unitDigit p z →
    μ.real {y | key e y = z} = 1 / ((p.val ^ e : ℕ) : ℝ) ^ 2
  total : μ.real Set.univ = 1 - (p.val : ℝ) ^ (-2:ℝ)
  h : Y → ℕ
  v : Y → ℕ
  d : Y → ℕ
  tail : ∀ i : ℕ, μ.real {y | i+2 ≤ h y} ≤ C * (p.val:ℝ) ^ (-(↑(i+2) : ℝ))
  valuation : ∀ e y z, key e y = key e z → min e (h y) = min e (h z)
  precision : ∀ e y z, h y - 1 + overhead b p ≤ e → key e y = key e z →
    v y = v z ∧ d y = d z
  tame : ¬p.val ∣ b → ∀ y, d y ≤ v y ∧ v y ≤ d y + m * (h y - 1)
  bound : ∀ y, v y ≤ m * h y
  wildBound : ℕ
  wild : p.val ∣ b → ∀ y, d y ≤ wildBound

namespace Residue
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {p : Nat.Primes} {m b e : ℕ}
    {C : ℝ} (A : Residue μ p m b C)

def k (y : Y) := A.h y - 1

theorem k_eq {y z : Y} (hr : A.key e y = A.key e z)
    (he : A.k y + overhead b p ≤ e) : A.k y = A.k z := by
  have h := A.valuation _ _ _ hr
  unfold k at he ⊢
  unfold overhead at he
  omega

theorem deep_eq {y z : Y} (hr : A.key e y = A.key e z)
    (he : 2 ≤ e) : 2 ≤ A.h y ↔ 2 ≤ A.h z := by
  have h := A.valuation _ _ _ hr
  omega

def ratio (y : Y) := (p.val : ℝ) ^ A.v y / (p.val : ℝ) ^ A.d y

theorem ratio_pos (y : Y) : 0 < A.ratio y := by
  have := p.property.pos
  unfold ratio
  positivity

theorem ratio_eq {y z : Y} (hr : A.key e y = A.key e z)
    (he : A.k y + overhead b p ≤ e) : A.ratio y = A.ratio z := by
  obtain ⟨hv, hd⟩ := A.precision _ _ _ he hr
  rw [ratio, ratio, hv, hd]

/-- The residual tests are defined by existence of a local lift. Relative
precision makes them independent of which lift is used. -/
def exactAt (a : ℕ) (z : Digit p e) : Prop := ∃ y, A.key e y = z ∧ A.k y = a

def deep (z : Digit p e) : Prop := ∃ y, A.key e y = z ∧ 2 ≤ A.h y

def charge (a : ℕ) (z : Digit p e) : ℝ :=
  if h : A.exactAt a z then A.ratio (Classical.choose h) else 1

theorem charge_pos (a : ℕ) (z : Digit p e) : 0 < A.charge a z := by
  unfold charge
  split
  · exact A.ratio_pos _
  · exact one_pos

theorem exact_iff {a : ℕ} (he : a + overhead b p ≤ e) (y : Y) :
    A.exactAt a (A.key e y) ↔ A.k y = a := by
  constructor
  · rintro ⟨z, hz, hk⟩
    exact (A.k_eq hz (hk.symm ▸ he)).symm.trans hk
  · exact fun h ↦ ⟨y, rfl, h⟩

theorem deep_iff (he : 2 ≤ e) (y : Y) :
    A.deep (A.key e y) ↔ 2 ≤ A.h y := by
  constructor
  · rintro ⟨z, hz, hk⟩
    exact (A.deep_eq hz he).mp hk
  · exact fun h ↦ ⟨y, rfl, h⟩

theorem charge_eq {a : ℕ} (he : a + overhead b p ≤ e) (y : Y)
    (ha : A.exactAt a (A.key e y)) : A.charge a (A.key e y) = A.ratio y := by
  rw [charge, dite_eq_left ha]
  obtain ⟨hz, hk⟩ := Classical.choose_spec ha
  exact A.ratio_eq hz (hk.symm ▸ he)

end Residue

end BeyondBox.FieldParameters
