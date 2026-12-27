module

public import BeyondBox.CrossModuli.Cost

/-!
# Selecting pairwise coprime assignments with small reciprocal sum
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossModuli

open scoped Topology


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def primes (x : ι → ℕ) := (∏ i, x i).primeFactors

def Independent (x : ι → ℕ) : Prop :=
  Pairwise (fun i j => (x i).Coprime (x j)) ∧
    ∑ p ∈ primes x, (p:ℝ)⁻¹ < 1/100

variable {x : ι → ℕ} {p : ℕ} (r : ι → ℕ → ℕ)

theorem overlap {i j} (hne : i ≠ j) (hi : p ∣ x i) (hj : p ∣ x j) :
    mass r x ≤ cost r p x := by
  have hk : (if i = j then 0 else penalty r p {i,j} x) = mass r x := by
    rw [ite_eq_right hne,penalty,ite_eq_left]
    simp [hi,hj]
  have h₀ (i j : ι) : 0 ≤ (if i = j then 0 else penalty r p {i,j} x) := by
    split <;> simp [penalty_nonneg]
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by positivity) (ones_nonneg ..)))
  exact hk.ge.trans ((single_le_sum (fun t _ => h₀ i t) (mem_univ j)).trans
    (single_le_sum (fun k _ => sum_nonneg fun t _ => h₀ k t) (mem_univ i)))

theorem charged (hp : p ∈ primes x) :
    (p:ℝ)⁻¹ * (100 * mass r x) ≤ cost r p x := by
  obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨i,_,hi⟩ := (h₁.prime.dvd_finsetProd_iff _).mp h₂
  have hk : mass r x ≤ ones r p x := by
    have he : penalty r p {i} x = mass r x := by simp [penalty,hi]
    exact he.ge.trans (single_le_sum (f:=fun j => penalty r p {j} x)
      (fun _ _ => penalty_nonneg ..) (mem_univ i))
  unfold cost
  exact (by ring : (p:ℝ)⁻¹*(100*mass r x) = 100*(p:ℝ)⁻¹*mass r x).le.trans
    ((mul_le_mul_of_nonneg_left hk (by positivity)).trans (le_add_of_nonneg_left (pairs_nonneg ..)))

theorem cheap (hx : ∀ i, 0 < x i)
    (hc : (∑ p ∈ primes x, cost r p x) < mass r x) : Independent x := by
  have hz := mass_nonneg r x
  constructor
  · intro i j hij
    apply Nat.coprime_of_dvd'
    intro p hp hi hj
    have hd : p ∈ primes x := Nat.mem_primeFactors.mpr
      ⟨hp,hi.trans (dvd_prod_of_mem x (mem_univ i)),(prod_pos fun i _ => hx i).ne'⟩
    exact (hc.not_ge ((overlap r hij hi hj).trans
      (single_le_sum (fun p _ => cost_nonneg r p x) hd))).elim
  · have hl := (sum_le_sum (fun p hp => charged r hp)).trans_lt hc
    rw [← sum_mul] at hl
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h hz]

end BeyondBox.CrossModuli
