module

public import BeyondBox.WeightedDiagonal.Fields
public import BeyondBox.SquareAlgebra.Box
public import BeyondBox.SquareAlgebra.Factors
public import BeyondBox.Icosahedron.Discriminants

/-!
# The two Frobenius tests and the arithmetic passage to fields
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open Icosahedron SquareAlgebra Polynomial NumberField

def branch (d u v : ℤ) := (R d u v).natAbs

def specialization (p : ℕ) [Fact p.Prime] (d u v : ℤ) : (ZMod p)[X] :=
  fPoly ((u : ZMod p) / d) ((v : ZMod p) / (d : ZMod p)^3)

structure Congruences (a : ℕ) (d u v : ℤ) : Prop where
  u_eq : u ≡ d [ZMOD 12]
  v_eq : v ≡ d^3 [ZMOD 12]
  mod_three : d ≡ 1 [ZMOD 3]
  mod_four : d ≡ -(a : ℤ) [ZMOD 4]

theorem fixed_primes {d u v : ℤ} {a : ℕ} (ha : a = 1 ∨ a = 3)
    (hc : Congruences a d u v) (hr : R d u v < 0) :
    branch d u v % 4 = a ∧ Irreducible (specialization 2 d u v) ∧
    specialization 3 d u v = (X-1)*(X+1)*(X^3+X^2-1) := by
  have hu₂ : ¬(2 : ℤ) ∣ d := by
    have hd := hc.mod_four
    unfold Int.ModEq at hd
    omega
  have hu₃ : ¬(3 : ℤ) ∣ d := by
    have hd := hc.mod_three
    unfold Int.ModEq at hd
    omega
  obtain ⟨u₂,v₂⟩ := affine_congr (p := 2) (by decide) hu₂ hc.u_eq hc.v_eq
  obtain ⟨u₃,v₃⟩ := affine_congr (p := 3) (by decide) hu₃ hc.u_eq hc.v_eq
  obtain ⟨_,hm⟩ := branch_congr_fixed hc.u_eq hc.v_eq
    (show (a : ℤ) = 1 ∨ (a : ℤ) = 3 by omega) hc.mod_three hc.mod_four
  refine ⟨?_,?_,?_⟩
  · unfold Int.ModEq at hm
    unfold branch
    omega
  · rw [specialization,u₂,v₂]
    exact irreducible_mod_two
  · rw [specialization,u₃,v₃]
    exact f_mod_three

/-- Inputs from specialization theory. The inertial alternatives are
the good-reduction and the simple-branch local calculations. -/
structure Splitting (d u v : ℤ) where
  T : RootTower
  indices : T.Indices
  real : FiveReal ((u : ℝ) / d) ((v : ℝ) / (d : ℝ)^3) →
    IsTotallyReal T.E ∧ IsTotallyReal T.L
  parity : IsSquare (fPoly ((u : ℚ) / d) ((v : ℚ) / (d : ℚ)^3)).discr →
    T.ρ.range ≤ alternatingGroup (Fin 5)
  frobenius₂ : Irreducible (specialization 2 d u v) →
    ∃ σ ∈ T.ρ.range, orderOf σ = 5
  frobenius₃ : specialization 3 d u v = (X-1)*(X+1)*(X^3+X^2-1) →
    Irreducible (X^3+X^2-1 : (ZMod 3)[X]) → ∃ σ ∈ T.ρ.range, orderOf σ = 3
  away : ∀ p : ℕ, p.Prime → ¬p ∣ branch d u v → T.Quiet p
  simple : ∀ p : ℕ, p.Prime → 5 < p → p ∣ branch d u v →
    ¬(p : ℤ) ∣ d * J d u → (branch d u v).factorization p = 1 → T.Switch p

theorem arithmetic_result {d u v : ℤ} {a : ℕ} (ha : a = 1 ∨ a = 3)
    (hc : Congruences a d u v) (hr : R d u v < 0)
    (hre : FiveReal ((u : ℝ) / d) ((v : ℝ) / (d : ℝ)^3))
    (hs : ∀ p : ℕ, p.Prime → p ∣ branch d u v →
      5 < p ∧ ¬(p : ℤ) ∣ d * J d u ∧ (branch d u v).factorization p = 1)
    (hE : Irreducible (specialization 2 d u v) → Nonempty (Splitting d u v)) :
    Squarefree (branch d u v) ∧ branch d u v % 4 = a ∧ Realizes (branch d u v) := by
  have hk : Squarefree (branch d u v) := by
    apply Nat.squarefree_of_factorization_le_one (by unfold branch; omega)
    intro p
    by_cases hp : p.Prime
    · by_cases h : p ∣ branch d u v
      · exact (hs p hp h).2.2.le
      · rw [Nat.factorization_eq_zero_of_not_dvd h]; decide
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; decide
  obtain ⟨hm,h₂,h₃⟩ := fixed_primes ha hc hr
  obtain ⟨E⟩ := hE h₂
  have halt := E.parity (by rw [discr_f]; exact IsSquare.sq _)
  refine ⟨hk,hm,E.T,E.T.realize hk (E.real hre) halt (E.frobenius₃ h₃ irreducible_three)
    (E.frobenius₂ h₂) E.away ?_ E.indices⟩
  intro p hp h
  obtain ⟨h5,hj,hn⟩ := hs p hp h
  exact ⟨by omega,E.simple p hp h5 h hj hn⟩

end BeyondBox.WeightedDiagonal
