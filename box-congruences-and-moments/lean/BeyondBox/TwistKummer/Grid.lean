module

public import BeyondBox.TwistKummer.Sparse
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp

/-!
# A logarithmic budget on finitely many Mordell–Weil lattices
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.TwistKummer

variable {V : Type*} {U : Set V} {allow : ℝ → V → Prop}

/-- Counting in a finite union of integer boxes. -/
theorem grid_bound {n t : ℕ} (s : Finset V) (code : V → Fin t × (Fin n → ℕ))
    (hinj : Set.InjOn code (s : Set V)) {X : ℝ} (hX : 0 ≤ X)
    (h : ∀ p ∈ s, ∀ i, ((code p).2 i : ℝ) ≤ X) :
    (s.card : ℝ) ≤ t * (X+1)^n := by
  let u := range (⌊X⌋₊+1)
  let v := (univ : Finset (Fin t)) ×ˢ Fintype.piFinset (fun _ : Fin n ↦ u)
  have hh : s.card ≤ v.card := by
    refine card_le_card_of_injOn code ?_ hinj
    intro p hp
    refine mem_product.mpr ⟨mem_univ _, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (h p hp i)))
  dsimp [v, u] at hh
  rw [card_product, card_univ, Fintype.card_fin, Fintype.card_piFinset_const, card_range] at hh
  refine (Nat.cast_le.mpr hh).trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add_left (Nat.floor_le hX) _) _) (by positivity)

/-- Explicit form of the fixed Mordell–Weil input. The tag distinguishes
torsion and signs. Absolute lattice coordinates grow at most linearly in
the budget, a weakening of the square-root bound from positive definiteness. -/
structure LatticeCode (allow : ℝ → V → Prop) (U : Set V) where
  rank : ℕ
  tags : ℕ
  code : V → Fin tags × (Fin rank → ℕ)
  injective : Set.InjOn code U
  A : ℝ
  pos : 0 < A
  bound : ∀ B, 0 ≤ B → ∀ p ∈ U, allow B p → ∀ i,
    ((code p).2 i : ℝ) ≤ A * (B+1)

theorem LatticeCode.count (L : LatticeCode allow U) (B : ℝ) (hB : 0 ≤ B) (s : Finset V)
    (hs : ∀ p ∈ s, p ∈ U ∧ allow B p) :
    (s.card : ℝ) ≤ L.tags * (L.A * (B+1) + 1)^L.rank := by
  have ha := L.pos
  exact grid_bound s L.code (L.injective.mono fun p hp ↦ (hs p hp).1)
    (by positivity) fun p hp ↦ L.bound B hB p (hs p hp).1 (hs p hp).2

theorem LatticeCode.sparse (L : LatticeCode allow U) {ρ : ℝ} (hr : 0 < ρ) :
    Sparse id allow ρ U := by
  let r := ρ / (L.rank + 1)
  have hr' : 0 < r := by
    unfold r
    positivity
  have hm : r * (L.rank + 1) = ρ := div_mul_cancel₀ _ (by positivity)
  have ha := L.pos
  let C := L.A/r + L.A + 1
  have hc : 0 < C := by
    unfold C
    positivity
  refine ⟨(L.tags + 1 : ℝ) * C ^ L.rank, by positivity, ?_⟩
  intro B hB s hs
  rw [image_id]
  refine (L.count B hB s hs).trans ?_
  have he : L.A * (B + 1) + 1 ≤ C * exp (r*B) := by
    have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (r*B))
      (show 0 ≤ L.A/r by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (one_le_exp (mul_nonneg hr'.le hB))
      (show 0 ≤ L.A + 1 by positivity)
    have hid : L.A/r * (r*B) = L.A*B := by field_simp
    unfold C
    linarith only [h₁, h₂, hid, show 0 ≤ L.A/r by positivity]
  refine le_trans (mul_le_mul (show (L.tags:ℝ) ≤ L.tags + 1 by linarith)
    (pow_le_pow_left₀ (by positivity) he L.rank) (by positivity) (by positivity)) ?_
  rw [mul_pow, ← exp_natCast_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  linarith only [congrArg (fun z ↦ z * B) hm, mul_nonneg hr'.le hB]

end BeyondBox.TwistKummer
