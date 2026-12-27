module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Projective primitive root classes and their local densities
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistDirections

variable {q : ℕ}

def primitiveMod (x : ZMod q × ZMod q) : Prop :=
  ∃ a b : ZMod q, a*x.1 + b*x.2 = 1

def unitMultiple (x : ZMod q × ZMod q) (u : (ZMod q)ˣ) :=
  ((u : ZMod q) * x.1, (u : ZMod q) * x.2)

theorem unitMultiple_injective {x : ZMod q × ZMod q} (hx : primitiveMod x) :
    Function.Injective (unitMultiple x) := by
  obtain ⟨a,b,h⟩ := hx
  have he (u : (ZMod q)ˣ) :
      a * (unitMultiple x u).1 + b * (unitMultiple x u).2 = (u : ZMod q) := by
    unfold unitMultiple
    change a * ((u : ZMod q)*x.1) + b * ((u : ZMod q)*x.2) = _
    linear_combination (u : ZMod q) * h
  intro u v huv
  apply Units.ext
  rw [← he u, ← he v, huv]

variable [NeZero q]

def orbitMod (x : ZMod q × ZMod q) := univ.image (unitMultiple x)

theorem card_orbitMod {x : ZMod q × ZMod q} (hx : primitiveMod x) :
    (orbitMod x).card = Nat.totient q := by
  rw [orbitMod, Finset.card_image_of_injective _ (unitMultiple_injective hx), card_univ,
    ZMod.card_units_eq_totient]

/-- An arbitrary choice of representatives, one from each primitive projective root class. -/
structure Classes (q : ℕ) [NeZero q] where
  reps : Finset (ZMod q × ZMod q)
  prim : ∀ r ∈ reps, primitiveMod r
  disjoint : (reps : Set (ZMod q × ZMod q)).PairwiseDisjoint orbitMod

def Classes.residues (R : Classes q) := R.reps.biUnion orbitMod

theorem Classes.card_residues (R : Classes q) :
    R.residues.card = R.reps.card * Nat.totient q := by
  rw [residues, Finset.card_biUnion R.disjoint,
    sum_congr rfl (fun x hx => card_orbitMod (R.prim x hx)), sum_const, smul_eq_mul]

theorem Classes.density {p h : ℕ} (hp : p.Prime) (hh : 0 < h)
    [NeZero (p^(2*h))] (R : Classes (p^(2*h))) :
    (R.residues.card : ℝ) / ((p:ℝ)^(2*h))^2 =
      (1 - 1/(p:ℝ)) * (R.reps.card : ℝ) / (p:ℝ)^(2*h) := by
  rw [R.card_residues, Nat.totient_prime_pow hp (by positivity)]
  push_cast [Nat.cast_sub hp.one_le]
  have hpp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have ht : (p:ℝ)^(2*h) = (p:ℝ)^(2*h-1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2*h)]
  rw [ht]
  field_simp

theorem primitive_density_zero (p : ℕ) [NeZero p] :
    (((univ : Finset (ZMod p × ZMod p)).erase (0,0)).card : ℝ) / (p:ℝ)^2 =
      1 - 1 / (p:ℝ)^2 := by
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_prod, ZMod.card]
  have hp : 0 < p := NeZero.pos _
  rw [Nat.cast_sub (show 1 ≤ p * p by exact Nat.mul_pos hp hp)]
  push_cast
  field_simp

/-- A good prime assigned to one irreducible factor. -/
def localA (p r h : ℕ) : ℝ :=
  (p:ℝ)^h * (1 - 1/(p:ℝ)) * r * (1/(p:ℝ)^(2*h) - 1/(p:ℝ)^(2*h+2))

def localB (p r h : ℕ) : ℝ := (r:ℝ) / (p:ℝ)^h

theorem localA_factor {p : ℕ} (hp : p.Prime) (r h : ℕ) :
    localA p r h = localB p r h * (1 - 1/(p:ℝ)) * (1 - 1/(p:ℝ)^2) := by
  have hpp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  unfold localA localB
  rw [pow_add, mul_comm 2 h, pow_mul]
  field_simp

theorem localA_bounds {p : ℕ} (hp : p.Prime) (r h : ℕ) :
    0 ≤ localA p r h ∧ localA p r h ≤ localB p r h := by
  have hpp : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have hb : 0 ≤ localB p r h := by unfold localB; positivity
  have hx : 0 ≤ 1 - 1 / (p:ℝ) := sub_nonneg.mpr
    ((div_le_one (by linarith : 0 < (p:ℝ))).mpr hpp)
  have hy : 0 ≤ 1 - 1 / (p:ℝ)^2 := sub_nonneg.mpr
    ((div_le_one (by positivity : 0 < (p:ℝ)^2)).mpr (one_le_pow₀ hpp))
  rw [localA_factor hp]
  exact ⟨mul_nonneg (mul_nonneg hb hx) hy,
    (mul_le_of_le_one_right (mul_nonneg hb hx) (sub_le_self _ (by positivity))).trans
      (mul_le_of_le_one_right hb (sub_le_self _ (by positivity)))⟩

end BeyondBox.TwistDirections
