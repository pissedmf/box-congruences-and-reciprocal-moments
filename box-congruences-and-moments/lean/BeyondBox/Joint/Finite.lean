module

public import BeyondBox.Joint.Residue

/-!
# At a place over the counting prime, with normalized absolute value
-/

@[expose] public section

noncomputable section

open Finset Matrix IsLocalRing
open scoped Classical

namespace BeyondBox.Joint

variable {R I J : Type*} [CommRing R] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

variable [IsLocalRing R] {p : ℕ} [Fact p.Prime] {W : Type*} [Fintype W]

theorem log_cost (T : AddSubgroup (W → ZMod p)) {r : ℕ} {t : ℝ}
    (ht : 0 ≤ t) (hr : Nat.card T ≤ p^r) :
    Real.log (Lattice.charge T t) ≤ r * t * Real.log p := by
  have h₀ : 0 < (Nat.card T:ℝ) := by exact_mod_cast Nat.card_pos
  have h := Real.log_le_log h₀ (show (Nat.card T:ℝ) ≤ (p:ℝ)^r by exact_mod_cast hr)
  rw [Real.log_pow] at h
  rw [Lattice.charge,Real.log_rpow h₀]
  linarith only [mul_le_mul_of_nonneg_left h ht]

/-- A local frame for the tautological lattice. M contains its columns
in the saturated lattice. The map A is the full integral quotient in
these coordinates, including the auxiliary identity block. -/
structure AtPrime (T : AddSubgroup (W → ZMod p)) (t : ℝ) where
  O : Type
  [ring : CommRing O]
  [localRing : IsLocalRing O]
  f : ZMod p →+* ResidueField O
  k : ℕ
  M : Matrix (Fin k) (Fin k) O
  A : Matrix W (Fin k) O
  lifts : Lifts T A f
  π : O
  contact : ∀ i j, π ∣ (A*M) i j
  norm : O →*₀ ℝ
  integral : ∀ x, norm x ≤ 1
  size : norm π = (p:ℝ)^(-t)
  nz : 0 < norm M.det

attribute [instance] AtPrime.ring AtPrime.localRing

variable {T : AddSubgroup (W → ZMod p)} {t : ℝ}

theorem AtPrime.bound (D : AtPrime T t) (ht : 0 ≤ t) :
    Real.log (D.norm D.M.det) ≤ -Real.log (Lattice.charge T t) := by
  obtain ⟨r,hr,u,hu⟩ := divides T D.A D.lifts D.M D.π D.contact
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h : D.norm D.M.det ≤ ((p:ℝ)^(-t))^r := by
    rw [hu,map_mul,map_pow,D.size]
    exact mul_le_of_le_one_right (by positivity) (D.integral u)
  have hl := Real.log_le_log D.nz h
  rw [Real.log_pow,Real.log_rpow hp] at hl
  linarith only [hl,log_cost T ht hr]

end BeyondBox.Joint
