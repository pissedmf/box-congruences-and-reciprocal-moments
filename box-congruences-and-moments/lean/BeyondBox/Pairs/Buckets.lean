module

public import BeyondBox.Pairs.Score

/-!
# Sampling primes with probabilities proportional to the reciprocal
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open BeyondBox.Pairs.Fourier Divisor

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def mass (s : Finset ℕ) : ℝ := ∑ p ∈ s, (p:ℝ)⁻¹

structure Buckets (ι : Type) where
  primes : ι → Finset ℕ
  prime : ∀ j p, p ∈ primes j → Nat.Prime p
  separate : ∀ j k p, p ∈ primes j → p ∈ primes k → j = k
  pos : ∀ j, 0 < mass (primes j)

namespace Buckets

variable (D : Buckets ι) (n : ι → ℕ)

def draw (j : ι) : Law ↥(D.primes j) where
  w p := (p.val:ℝ)⁻¹ / mass (D.primes j)
  nonneg p := div_nonneg (by positivity) (D.pos j).le
  total := by
    rw [← sum_div]
    have he : ∑ p : D.primes j, (p.val:ℝ)⁻¹ = mass (D.primes j) :=
      (sum_subtype _ (fun p => Iff.rfl) (fun p : ℕ => (p:ℝ)⁻¹)).symm
    rw [he,div_self (D.pos j).ne']

def model : Experiment ι where
  α j := ↥(D.primes j)
  bins j := ⟨D.draw j,fun p => log p.val / 2⟩
  count := n

abbrev Sample := (D.model n).Sample

abbrev Slot (n : ι → ℕ) := (j : ι) × Fin (n j)

def picked (w : D.Sample n) (i : Slot n) : ℕ := (w i.1 i.2).val

def output (w : D.Sample n) := item (D.picked n w) univ

def factor := ∏ j, mass (D.primes j) ^ n j

omit [Fintype ι] [DecidableEq ι] in
theorem valid (j : ι) (p : D.primes j) : Nat.Prime p.val := D.prime j _ p.property

omit [DecidableEq ι] in
theorem prime_at (w : D.Sample n) (i) : Nat.Prime (D.picked n w i) :=
  D.valid _ _

omit [DecidableEq ι] in
theorem positive : 0 < D.factor n := prod_pos fun j _ => pow_pos (D.pos j) _

omit [DecidableEq ι] in
theorem output_pos (w : D.Sample n) : 0 < D.output n w :=
  prod_pos fun i _ => (D.prime_at n w i).pos

theorem probability (w : D.Sample n) :
    (D.model n).law.w w = (D.output n w : ℝ)⁻¹ / D.factor n := by
  have hp : (D.output n w : ℝ) = ∏ j, ∏ i, ((w j i).val:ℝ) := by
    rw [output,item,Nat.cast_prod,Fintype.prod_sigma]
    rfl
  rw [hp,factor]
  simp only [Experiment.law,Law.pi,model,draw,prod_div_distrib,prod_const,prod_inv_distrib]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  change _ ^ (univ : Finset (Fin (n j))).card = _
  rw [card_univ,Fintype.card_fin]

omit [DecidableEq ι] in
theorem indices (w : D.Sample n) (h : Function.Injective (D.picked n w)) :
    Indexes (D.model n) w (D.picked n w) :=
  ⟨⟨D.prime_at _ _,h⟩,rfl⟩

end Buckets

end BeyondBox.Pairs
