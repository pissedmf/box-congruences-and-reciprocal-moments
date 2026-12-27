module

public import BeyondBox.TwistParameters.Primitive
public import Mathlib.Logic.Encodable.Basic

/-!
# Ordinary congruence classes in the integer plane
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.TwistParameters

namespace Plane

abbrev Pair := ℤ × ℤ

def content (v : Pair) := Nat.gcd v.1.natAbs v.2.natAbs

def primitive (S : Finset Pair) : Finset Pair :=
  S.filter fun v => content v = 1

def multiples (S : Finset Pair) (d : ℕ) : Finset Pair :=
  S.filter fun v => d ∣ v.1.natAbs ∧ d ∣ v.2.natAbs

/-- The original area stays unscaled until division by the lattice determinant.
Nonprimitive residue pairs at a prime of q have already been discarded. -/
structure Ordinary (S : Finset Pair) (q : ℕ) (A P C : ℝ) : Prop where
  modulus : 0 < q
  nonzero : ∀ v ∈ S, 0 < v.1.natAbs ∨ 0 < v.2.natAbs
  box : ∀ v ∈ S, (v.1.natAbs : ℝ) ≤ P ∧ (v.2.natAbs : ℝ) ≤ P
  local_unit : ∀ v ∈ S, Nat.Coprime (content v) q
  area : |A| ≤ C * P^2
  ordinary : ∀ d : ℕ, 0 < d → (d : ℝ) ≤ P → d.Coprime q →
    |((multiples S d).card : ℝ) - A / ((q : ℝ) * d)^2| ≤
      C * (1 + P / ((q : ℝ) * d))

def recover (n : ℕ) : Pair :=
  Function.invFun (@Encodable.encode Pair _) n

@[simp] private lemma recover_encode (v : Pair) :
    recover (Encodable.encode v) = v :=
  Function.leftInverse_invFun Encodable.encode_injective v

def tile (S : Finset Pair) (q : ℕ) (A : ℝ) : Tile where
  points := S.image Encodable.encode
  content := fun i => content (recover i)
  modulus := q
  area := A / (q : ℝ)^2

variable {S : Finset Pair} {q d : ℕ} {A P C : ℝ}

lemma primitive_eq : (tile S q A).primitive = ((primitive S).card : ℝ) := by
  unfold Tile.primitive
  simp only [tile]
  rw [sum_image Encodable.encode_injective.injOn]
  simp [primitive]

lemma multiples_eq : (tile S q A).multiples d = ((multiples S d).card : ℝ) := by
  unfold Tile.multiples
  simp only [tile]
  rw [sum_image Encodable.encode_injective.injOn]
  simp [multiples, content, Nat.dvd_gcd_iff]

lemma Ordinary.content_bounds (h : Ordinary S q A P C) (v : Pair) (hv : v ∈ S) :
    0 < content v ∧ (content v : ℝ) ≤ P := by
  rcases h.nonzero v hv with h1 | h2
  · exact ⟨Nat.gcd_pos_of_pos_left _ h1,
      (Nat.cast_le.mpr (Nat.gcd_le_left _ h1)).trans (h.box v hv).1⟩
  · exact ⟨Nat.gcd_pos_of_pos_right _ h2,
      (Nat.cast_le.mpr (Nat.gcd_le_right _ h2)).trans (h.box v hv).2⟩

/-- Refine by a content divisor. Incompatible divisors cost zero, including
their area contribution. -/
theorem Ordinary.regular (h : Ordinary S q A P C) (hC : 0 ≤ C) (hP : 0 ≤ P) :
    (tile S q A).Regular P C := by
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast h.modulus
  constructor
  · intro i hi
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
    simpa [tile] using (h.content_bounds _ hv).1
  · intro i hi
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
    simpa [tile] using (h.content_bounds _ hv).2
  · simp only [tile, abs_div, abs_of_nonneg (sq_nonneg (q : ℝ))]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ hq)).trans h.area
  · intro d hd hdp
    rw [multiples_eq, Tile.expected]
    split
    next hu =>
      change d.Coprime q at hu
      simp only [tile, div_div, ← mul_pow]
      refine (h.ordinary _ hd hdp hu).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl ?_) hC)
      exact div_le_div_of_nonneg_left hP (by positivity)
        (le_mul_of_one_le_left (Nat.cast_nonneg d) hq)
    next hu =>
      change ¬d.Coprime q at hu
      have hm : multiples S d = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro v hv he
        exact hu (Nat.Coprime.of_dvd_left (Nat.dvd_gcd_iff.mpr he) (h.local_unit v hv))
      rw [hm, card_empty, Nat.cast_zero, sub_zero, abs_zero]
      positivity

/-- Primitive local mass of a single admissible class modulo q. -/
def residueMass (q : ℕ) : ℝ :=
  ∑' d : ℕ, mob d * (if d.Coprime q then 1 / ((q:ℝ) * d)^2 else 0)

lemma main_eq : (tile S q A).main = A * residueMass q := by
  rw [Tile.main, residueMass, ← tsum_mul_left]
  apply tsum_congr
  intro d
  simp only [Tile.expected, tile, mul_pow, div_div]
  split <;> ring

end Plane

end BeyondBox.TwistParameters
