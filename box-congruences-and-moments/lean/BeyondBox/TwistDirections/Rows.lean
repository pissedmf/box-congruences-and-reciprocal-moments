module

public import BeyondBox.TwistDirections.Arithmetic
public import BeyondBox.TwistDirections.Census
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The finite lattice tables for a fixed real and logarithmic window
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistDirections

abbrev Entry (P W : Type*) := Σ _ : P, Σ _ : ℕ, W

variable {n : ℕ} {P V W : Type*} {T : Profiles n P} {J : Finset (Fin n)}
  {α η X C E z v : ℝ} {K : ℕ}

/-- All roots over a fixed profile are allowed at the lifting modulus.
The coincidence of vector sets identifies the exact square-part term. -/
structure Rows (G : Census T V J α η X C E) (W : Type*) (v z : ℝ) (K : ℕ) where
  row : ∀ p, Row V (T.m p)
  table : ∀ p, Roots (row p) W
  err : Entry P W → ℝ
  census : ∀ p ∈ T.core J (4*α) η X,
    ((row p).vectors.filter fun y => (row p).sq y = T.m p) = G.window p
  bound : ∀ p ∈ T.core J (4*α) η X, K ≤ (row p).bound
  density : ∀ p ∈ T.core J (4*α) η X, Density ((table p).mass z) (T.a p)
  lattice : ∀ p ∈ T.core J (4*α) η X, ∀ k ∈ Icc 1 K, ∀ j ∈ (table p).roots k,
    |(table p).count k j - Real.sqrt X * v * rootCore z (T.m p) k| ≤ err ⟨p,k,j⟩

namespace Rows

variable {G : Census T V J α η X C E} (D : Rows G W v z K)

def retained : Finset (Entry P W) :=
  (T.core J (4*α) η X).sigma fun p => (Icc 1 K).sigma (D.table p).roots

def discarded : Finset (Entry P V) :=
  (T.core J (4*α) η X).sigma fun p => (Ioc K (D.row p).bound).sigma fun k =>
    (D.row p).vectors.filter fun y => (T.m p * k)^2 ∣ (D.row p).q y

def densLoss := ∑ p ∈ T.core J (4*α) η X, densityTail ((D.table p).mass z) K

def estimate (p : P) (hp : p ∈ T.core J (4*α) η X) :
    RootEstimate (D.table p) (Real.sqrt X) v z (T.a p) K :=
  ⟨D.bound p hp, D.density p hp, fun k j => D.err ⟨p,k,j⟩, D.lattice p hp⟩

theorem discarded_card :
    (D.discarded.card:ℝ) = ∑ p ∈ T.core J (4*α) η X, (D.row p).tail K := by
  simp only [discarded, card_sigma, Nat.cast_sum, Row.tail, Row.latticeCount]

theorem on_window (hv : 0 ≤ v) :
    |G.coreCount - Real.sqrt X * v * T.prefactor J (4*α) η X| ≤
      (D.discarded.card:ℝ) + (∑ e ∈ D.retained, D.err e) + Real.sqrt X * v * D.densLoss := by
  rw [D.discarded_card, retained, sum_sigma, densLoss, Profiles.prefactor, Census.coreCount,
    mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro p hp
  rw [← D.census p hp, sum_sigma]
  exact (D.estimate p hp).sieve (Real.sqrt_nonneg X) hv

theorem mem_retained {e : Entry P W} :
    e ∈ D.retained ↔ e.1 ∈ T.core J (4*α) η X ∧
      e.2.1 ∈ Icc 1 K ∧ e.2.2 ∈ (D.table e.1).roots e.2.1 := by
  simp only [retained, mem_sigma]

theorem mem_discarded {e : Entry P V} :
    e ∈ D.discarded ↔ e.1 ∈ T.core J (4*α) η X ∧
      e.2.1 ∈ Ioc K (D.row e.1).bound ∧ e.2.2 ∈ (D.row e.1).vectors ∧
      (T.m e.1 * e.2.1)^2 ∣ (D.row e.1).q e.2.2 := by
  simp only [discarded, mem_sigma, mem_filter]

theorem weighted (f : P → ℝ) :
    (∑ e ∈ D.retained, f e.1) =
      ∑ p ∈ T.core J (4*α) η X, ∑ k ∈ Icc 1 K, (((D.table p).roots k).card:ℝ) * f p := by
  rw [retained, sum_sigma]
  apply sum_congr rfl
  intro p _
  rw [sum_sigma]
  apply sum_congr rfl
  intro k _
  change (∑ _ ∈ (D.table p).roots k, f p) = _
  rw [sum_const,nsmul_eq_mul]

theorem weighted_le {M r : ℝ} (f : P → ℝ) (hf : ∀ p, 0 ≤ f p)
    (hM : 0 ≤ M)
    (hh : ∀ p ∈ T.core J (4*α) η X, T.m p * f p ≤ r)
    (hg : ∀ p ∈ T.core J (4*α) η X, ∀ k ∈ Icc 1 K,
      (((D.table p).roots k).card:ℝ) ≤ M * T.b p * T.m p) :
    (∑ e ∈ D.retained, f e.1) ≤ M * K * r * ∑ p ∈ T.core J (4*α) η X, T.b p := by
  rw [D.weighted, mul_sum]
  apply sum_le_sum
  intro p hp
  have h (k) (hk : k ∈ Icc 1 K) :
      (((D.table p).roots k).card:ℝ) * f p ≤ M * T.b p * r := by
    refine (mul_le_mul_of_nonneg_right (hg p hp k hk) (hf p)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hh p hp) (mul_nonneg hM (T.major.nonneg p))
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  exact le_of_eq (by ring)

end Rows

end BeyondBox.TwistDirections
