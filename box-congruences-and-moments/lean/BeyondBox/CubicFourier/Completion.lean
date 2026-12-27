module

public import BeyondBox.CubicFourier.Orthogonality
public import Mathlib.Tactic.FieldSimp

/-!
# Finite completion with exceptional classes at a lower modulus
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

variable {p N : ℕ} {X : Type*}

theorem dual_orthogonal [NeZero N] (a b : Plane N) :
    (∑ ℓ : Plane N, ZMod.stdAddChar (pairing a ℓ - pairing b ℓ)) =
      if a = b then (N : ℂ) ^ 2 else 0 := by
  have e (ℓ : Plane N) : pairing a ℓ - pairing b ℓ =
      ℓ.1 * (a.1 - b.1) + ℓ.2 * (a.2 - b.2) := by unfold pairing; ring
  rw [Fintype.sum_prod_type]
  simp_rw [e, AddChar.map_add_eq_mul, ← mul_sum, ← sum_mul]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
  simp only [ZMod.card, sub_eq_zero, Prod.ext_iff]
  split_ifs <;> simp_all [sq]

variable [Fact p.Prime]

/-- Unnormalized transform of a weight, with the affine change of variables included. -/
def wt (S : Finset X) (w : X → ℂ) (r : X → Plane (p ^ 2)) (ℓ : Plane (p ^ 2)) :=
  ∑ x ∈ S, w x * ZMod.stdAddChar (-pairing (r x) ℓ)

theorem completion_identity (S : Finset X) (w : X → ℂ) (r : X → Plane (p ^ 2))
    (K : Plane (p ^ 2) → ℂ) :
    (∑ ℓ, wt S w r ℓ * coeff K ℓ) = (p : ℂ) ^ 4 * ∑ x ∈ S, w x * K (r x) := by
  unfold wt coeff
  simp_rw [sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  have e (y ℓ : Plane (p ^ 2)) :
      w x * ZMod.stdAddChar (-pairing (r x) ℓ) * (K y * ZMod.stdAddChar (pairing y ℓ)) =
      (w x * K y) * ZMod.stdAddChar (pairing y ℓ - pairing (r x) ℓ) := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [e, ← mul_sum, dual_orthogonal, mul_ite, mul_zero]
  rw [sum_ite_eq']
  simp only [mem_univ, ite_true, Nat.cast_pow]
  ring

/-- The two norms of the weight transform used for completion. -/
structure SmoothMass (S : Finset X) (w : X → ℂ) (r : X → Plane (p ^ 2)) (A M : ℝ) : Prop where
  total : ∑ ℓ, ‖wt S w r ℓ‖ ≤ M * (p : ℝ) ^ 4
  residue : ∀ y, (∑ ℓ : Plane (p ^ 2) with red ℓ = y, ‖wt S w r ℓ‖) ≤ M * A

theorem exceptional_mass {S : Finset X} {w : X → ℂ} {r : X → Plane (p ^ 2)} {A M : ℝ}
    (h : SmoothMass S w r A M) (E : Finset (Plane p)) :
    ∑ ℓ : Plane (p ^ 2) with red ℓ ∈ E, ‖wt S w r ℓ‖ ≤ (#E : ℝ) * (M * A) := by
  have e (ℓ : Plane (p ^ 2)) : (if red ℓ ∈ E then ‖wt S w r ℓ‖ else 0) =
      ∑ y ∈ E, if red ℓ = y then ‖wt S w r ℓ‖ else 0 := by simp
  simp_rw [sum_filter, e]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun y _ => ?_
  simpa only [sum_filter] using h.residue y

theorem completion {I J : Type*} {S : Finset X} {w : X → ℂ} {r : X → Plane (p ^ 2)}
    {A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hw : SmoothMass S w r A M)
    {K : Plane (p ^ 2) → ℂ} (P : Packet p I) (h : P.realizes K)
    {d : ℕ} (hc : Components P.points (fun i => P.target i.1 i.2) J p d) :
    ‖∑ x ∈ S, w x * K (r x)‖ ≤ M * ((d : ℝ) * p ^ 2 + d ^ 3 * A / p) := by
  obtain ⟨E,hE,hall,hreg⟩ := P.fourier h hc
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hex := (exceptional_mass hw E).trans (mul_le_mul_of_nonneg_right
    (show (#E : ℝ) ≤ d by exact_mod_cast hE) (mul_nonneg hM hA))
  have aux (ℓ) : ‖wt S w r ℓ * coeff K ℓ‖ ≤
      ‖wt S w r ℓ‖ * (d * (p : ℝ) ^ 2) +
      (if red ℓ ∈ E then ‖wt S w r ℓ‖ else 0) * ((d : ℝ) ^ 2 * p ^ 3) := by
    rw [norm_mul]
    split_ifs with he
    · refine (mul_le_mul_of_nonneg_left (hall ℓ) (norm_nonneg _)).trans_eq ?_
      ring
    · rw [zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (hreg ℓ he) (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (pow_pos hp 4)
  calc
    _ = ‖∑ ℓ, wt S w r ℓ * coeff K ℓ‖ := by
      rw [completion_identity, norm_mul, norm_pow, Complex.norm_natCast]
    _ ≤ _ := norm_sum_le_of_le univ fun ℓ _ => aux ℓ
    _ = (∑ ℓ, ‖wt S w r ℓ‖) * (d * (p : ℝ) ^ 2) +
        (∑ ℓ : Plane (p ^ 2) with red ℓ ∈ E, ‖wt S w r ℓ‖) * ((d : ℝ) ^ 2 * p ^ 3) := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_filter]
    _ ≤ M * (p : ℝ) ^ 4 * (d * (p : ℝ) ^ 2) +
        (d * (M * A)) * ((d : ℝ) ^ 2 * p ^ 3) :=
      add_le_add (mul_le_mul_of_nonneg_right hw.total (by positivity))
        (mul_le_mul_of_nonneg_right hex (by positivity))
    _ = _ := by field_simp

end BeyondBox.CubicFourier
