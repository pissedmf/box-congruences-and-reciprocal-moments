module

public import BeyondBox.CrossDistribution.Basic
public import Mathlib.NumberTheory.Primorial

/-!
# Regular prime tests in a crossing block
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossCensus

open BeyondBox.CrossBase BeyondBox.TwistAsymptotic

variable {A B : ℤ} {K : ℝ} {L P p : ℕ} {s : Scale} {z : Triple} {x : Row}

lemma small_prime (hp : p.Prime) : p ∣ primorial L ↔ p ≤ L := by
  have h : p ∈ (primorial L).primeFactors ↔ p ∣ primorial L := by
    rw [Nat.mem_primeFactors]
    simp [hp, primorial_ne_zero]
  rw [← h, primeFactors_primorial]
  change p ∈ (range (L+1)).filter Nat.Prime ↔ _
  simp [hp]

def base (K : ℝ) (s : Scale) (P : ℕ) (z : Triple) :=
  rows K s P z.j z.θ 1 1 z.q

def main (K : ℝ) (s : Scale) (P : ℕ) (z : Triple) : ℝ :=
  K * s.H * s.W / ((P:ℝ)^2*(z.q:ℝ)^2)

def divides (K : ℝ) (s : Scale) (P : ℕ) (z : Triple) (p : ℕ) :=
  if p ∣ z.q then rows K s P z.j z.θ 1 p z.q else rows K s P z.j z.θ p 1 z.q

def squares (A B : ℤ) (K : ℝ) (s : Scale) (P : ℕ) (z : Triple) (p : ℕ) :=
  (base K s P z).filter fun x => x.1.Coprime (b z x) ∧ SqBad A B z x p

def common (K : ℝ) (s : Scale) (P : ℕ) (z : Triple) (p : ℕ) :=
  if p.Coprime (z.j * z.q) ∧ ¬ Resonant s P z.j z.θ p p z.q then
    rows K s P z.j z.θ p p z.q
  else ∅

/-- Data supplied at a fixed scale by quadratic distribution and the
exclusion of short resonances. -/
structure Early (A B : ℤ) (K : ℝ) (P : ℕ) (s : Scale) (z : Triple) : Prop where
  hk : 1 ≤ K
  hp : 0 < P
  hz : Good A B P s z
  ht : 10 ≤ s.t
  tk : 4 * K ≤ s.t
  estimate : ∀ j θ r v n : ℕ,
    0 < r → 0 < v → (v:ℝ) ≤ s.t^270 → s.R ≤ n → r.Coprime P → (r*P).Coprime n →
    ¬ Resonant s P j θ r v n →
    |((rows K s P j θ r v n).card:ℝ) - K*s.H*s.W / ((r:ℝ)*v*(P:ℝ)^2*(n:ℝ)^2)| ≤
      s.W / ((v:ℝ)*s.t^14)
  excluded : ∀ {r v n θ : ℕ}, 0 < v → (r:ℝ) ≤ s.t^20 → (v:ℝ) ≤ s.t^20 →
    z.q ∣ n → (n:ℝ) ≤ (z.q:ℝ)*s.t^20 → (z.q:ℤ)^2 ∣ (θ:ℤ)-z.θ →
    ¬ Resonant s P z.j θ r v n

lemma width (s : Scale) : 0 < s.W := (pow_pos (one_pos.trans_le s.start) _).trans_le s.w

lemma qpos (hz : Good A B P s z) : 0 < z.q :=
  Nat.cast_pos.mp ((pow_pos (one_pos.trans_le s.start) _).trans_le (s.r.trans hz.q))

lemma jpos (hz : Good A B P s z) : 0 < z.j :=
  Nat.cast_pos.mp ((pow_pos (one_pos.trans_le s.start) _).trans_le (s.j.trans hz.j))

lemma main_nonneg (hk : 1 ≤ K) : 0 ≤ main K s P z := by
  have hw := width s
  have ht := one_pos.trans_le s.start
  unfold main Scale.H
  positivity

lemma pq_cop (hz : Good A B P s z) : P.Coprime z.q :=
  (hz.away.of_dvd_left (dvd_mul_left _ _)).symm

lemma j_small (ht : 10 ≤ s.t) (hz : Good A B P s z) : (z.j:ℝ) ≤ s.t^20 := by
  have ht' := one_pos.trans_le s.start
  calc
    _ ≤ 2 * s.t ^ 4 := hz.jlt.le.trans (by gcongr; exact s.jle)
    _ ≤ s.t * s.t ^ 4 := by gcongr; linarith
    _ = s.t ^ 5 := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ s.start (by decide)

lemma jq_size (ht : 10 ≤ s.t) (hz : Good A B P s z) :
    ((z.j * z.q : ℕ) : ℝ) ≤ s.t ^ 2000 := by
  have ht' := one_pos.trans_le s.start
  have hr : 1 ≤ s.R := (one_le_pow₀ s.start).trans s.r
  have hr' : s.R ≤ s.t ^ 1007 := (le_self_pow₀ hr (by decide : 2 ≠ 0)).trans s.rle
  rw [Nat.cast_mul]
  calc
    _ ≤ s.t^20 * (8 * s.R) := by gcongr; exact j_small ht hz; exact hz.qlt.le
    _ ≤ s.t^20 * (s.t * s.t^1007) := by gcongr; linarith
    _ = s.t ^ 1028 := by rw [← pow_succ', ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ s.start (by decide)

end BeyondBox.CrossCensus
