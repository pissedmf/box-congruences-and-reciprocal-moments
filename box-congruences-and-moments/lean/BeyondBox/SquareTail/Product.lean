module

public import BeyondBox.SquareTail.Wedge
public import BeyondBox.SquareTail.Local
public import BeyondBox.SquareTail.Tree

/-!
# Relative logarithmic heights on the resolved product
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareTail

open Real

inductive Axis | d | u | v

def coord (x : Site) : Axis → ℤ
  | .d => x.1
  | .u => x.2.1
  | .v => x.2.2

variable {r s p : ℕ}

def agrees (x : Fin s → Site) (j : Axis) (p : ℕ) :=
  ∀ i k, (p : ℤ) ∣ coord (x i) j - coord (x k) j

def interior (x : Fin s → Site) (p : ℕ) :=
  ∀ i, ¬ (p : ℤ) ∣ boundary (x i)

structure Auxiliary (x : Fin s → Site) (K p q l : ℕ) : Prop where
  p_prime : p.Prime
  q_prime : q.Prime
  l_prime : l.Prime
  p_good : K < p
  q_good : K < q
  l_good : K < l
  pq : p ≠ q
  pl : p ≠ l
  ql : q ≠ l
  dp : agrees x .d p
  uq : agrees x .u q
  vl : agrees x .v l
  int_p : interior x p
  int_q : interior x q
  int_l : interior x l

/-- Local coordinates at divisors of the relative logarithmic volume,
and an effective-divisor height for each one. The local heights are
normalized up to fixed constants so that all remaining terms have
nonnegative sum. The term a is zero for divisors over the boundary. -/
structure Divisors (r K : ℕ) (x : Fin (r+2) → Site) where
  components : Finset ℕ
  coeff : ℕ → ℤ
  a : ℕ → Axis → ℕ
  l : ℕ → ℕ → ℕ
  chart : ∀ e ∈ components, ∀ j, Reading r (a e j) (coeff e)
  meet : ∀ p : ℕ, p.Prime → K < p → interior x p → ∀ j, agrees x j p →
    ∃ e ∈ components, 0 < a e j ∧ 0 < l e p
  height : ℕ → ℝ
  metric : ∀ e ∈ components, ∀ A : Finset ℕ, (∀ p ∈ A, p.Prime ∧ K < p) →
    ∑ p ∈ A, (l e p : ℝ) * log p ≤ height e

namespace Divisors

variable {K : ℕ} {x : Fin (r+2) → Site} (D : Divisors r K x)

def amount := ∑ e ∈ D.components, (D.coeff e : ℝ) * D.height e

def orderAt (p : ℕ) := ∑ e ∈ D.components, (D.coeff e : ℝ) * D.l e p

theorem nonneg (e : ℕ) (he : e ∈ D.components) : 0 ≤ (D.coeff e : ℝ) := by
  have h := (D.chart e he .d).charge
  have hz : (0 : ℤ) ≤ D.coeff e := le_trans (by positivity) h
  exact_mod_cast hz

theorem local_bound (hp : p.Prime) (hK : K < p) (hint : interior x p)
    {j : Axis} (hj : agrees x j p) : (r : ℝ) ≤ D.orderAt p := by
  obtain ⟨e,he,ha,hl⟩ := D.meet _ hp hK hint _ hj
  have hc : (r:ℤ) ≤ D.coeff e := le_trans
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast ha)) (D.chart e he j).charge
  refine le_trans ?_ (single_le_sum (f := fun e => (D.coeff e : ℝ) * D.l e p)
    (fun k hk => mul_nonneg (D.nonneg k hk) (Nat.cast_nonneg _)) he)
  exact (show (r:ℝ) ≤ D.coeff e by exact_mod_cast hc).trans
    (le_mul_of_one_le_right (D.nonneg e he) (by exact_mod_cast hl))

theorem finite_lower (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime ∧ K < p) :
    ∑ p ∈ A, D.orderAt p * log p ≤ D.amount := by
  unfold orderAt amount
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun e he => ?_
  simp_rw [mul_assoc]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (D.metric e he A hA) (D.nonneg e he)

theorem three {q l : ℕ} (h : Auxiliary x K p q l) :
    r * (log p + log q + log l) ≤ D.amount := by
  let A := ({p,q,l} : Finset ℕ)
  have hA : ∀ t ∈ A, t.Prime ∧ K < t := by
    intro t ht
    simp only [A,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact ⟨h.p_prime,h.p_good⟩
    · exact ⟨h.q_prime,h.q_good⟩
    · exact ⟨h.l_prime,h.l_good⟩
  have hl := D.finite_lower A hA
  simp only [A, sum_insert (by simp [h.pq,h.pl] : p ∉ ({q,l} : Finset ℕ)),
    sum_insert (by simp [h.ql] : q ∉ ({l} : Finset ℕ)),sum_singleton] at hl
  have hp := mul_le_mul_of_nonneg_right (D.local_bound h.p_prime h.p_good h.int_p h.dp)
    (nonneg_log h.p_prime)
  have hq := mul_le_mul_of_nonneg_right (D.local_bound h.q_prime h.q_good h.int_q h.uq)
    (nonneg_log h.q_prime)
  have ht := mul_le_mul_of_nonneg_right (D.local_bound h.l_prime h.l_good h.int_l h.vl)
    (nonneg_log h.l_prime)
  linarith

end Divisors

end BeyondBox.SquareTail
