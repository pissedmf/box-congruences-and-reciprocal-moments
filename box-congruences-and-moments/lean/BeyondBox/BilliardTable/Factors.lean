module

public import BeyondBox.BilliardTable.Harmonic

/-!
# Separating the small factor and the two attached primes
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

structure Scale (i : ℕ) (z : ℝ) : Prop where
  large : 3000 ≤ log (X i)
  cut : z < exp (log (X i) / 3)

structure Small (i : ℕ) (z : ℝ) (a : ℕ) : Prop where
  pos : 0 < a
  size : log a ≤ log (X i) / 6
  smooth : ∀ p : ℕ, Nat.Prime p → p ∣ a → (p : ℝ) ≤ z

structure Selection (a : ℕ) (D : Finset ℕ) : Prop where
  divides : ∀ d ∈ D, d ∣ a
  separated : ∀ d ∈ D, ∀ e ∈ D, d ≠ e → 1 ≤ |log d - log e|

def choices (i d : ℕ) : Finset ℕ := window (√(X i) / d)

variable {i a d p : ℕ} {z : ℝ}

theorem Small.endpoint (ha : Small i z a) (hs : Scale i z) (hd : d ∣ a) :
    0 < √(X i) / d ∧ log (X i) / 3 ≤ log (√(X i) / d) ∧
    log (√(X i) / d) ≤ log (X i) := by
  have hx := X_pos i
  have hp : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hd ha.pos
  have h₁ := log_le_log hp (show (d : ℝ) ≤ a by exact_mod_cast Nat.le_of_dvd ha.pos hd)
  have h₂ := log_nonneg (show 1 ≤ (d : ℝ) by exact_mod_cast Nat.pos_of_dvd_of_pos hd ha.pos)
  rw [log_div (by positivity) hp.ne', log_sqrt hx.le]
  exact ⟨by positivity, by linarith [ha.size], by linarith [hs.large]⟩

theorem Small.spec (ha : Small i z a) (hs : Scale i z) (hd : d ∣ a)
    (hp : p ∈ choices i d) :
    Nat.Prime p ∧ z < p ∧ √(X i) ≤ ((d*p : ℕ) : ℝ) ∧
    ((d*p : ℕ) : ℝ) ≤ 11 / 10 * √(X i) := by
  obtain ⟨hy, hl, _⟩ := ha.endpoint hs hd
  obtain ⟨h, h₁, h₂⟩ := mem_window hy hp
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hd ha.pos
  refine ⟨h, (hs.cut.trans_le ((le_log_iff_exp_le hy).mp hl)).trans_le h₁, ?_, ?_⟩
  · rw [Nat.cast_mul, mul_comm]
    exact (div_le_iff₀ hd₀).mp h₁
  · rw [Nat.cast_mul, mul_comm]
    rw [← mul_div_assoc] at h₂
    exact (le_div_iff₀ hd₀).mp h₂

theorem Small.count (mt : Mertens) (ha : Small i z a) (hs : Scale i z) (hd : d ∣ a)
    {F : Finset ℕ} (hF : F.card ≤ 3) :
    √(X i) / d / (100 * log (X i)) ≤ ((choices i d \ F).card : ℝ) := by
  obtain ⟨hy, hl, hu⟩ := ha.endpoint hs hd
  exact window_count mt hy (by linarith [hs.large]) hu hF

theorem Selection.unique {D : Finset ℕ} {e : ℕ} (hD : Selection a D) (ha : Small i z a)
    (hd : d ∈ D) (he : e ∈ D) (hp : p ∈ choices i d) (hq : p ∈ choices i e) :
    d = e := by
  by_contra hn
  have hx := X_pos i
  have hd₀ : 0 < d := Nat.pos_of_dvd_of_pos (hD.divides d hd) ha.pos
  have he₀ : 0 < e := Nat.pos_of_dvd_of_pos (hD.divides e he) ha.pos
  obtain ⟨_,hl₁,hu₁⟩ := mem_segment.mp hp
  obtain ⟨_,hl₂,hu₂⟩ := mem_segment.mp hq
  rw [log_div (by positivity) (by positivity)] at hl₁ hu₁ hl₂ hu₂
  exact (not_lt.mpr (hD.separated d hd e he hn)) (abs_lt.mpr ⟨by linarith, by linarith⟩)

theorem Small.coprime {n : ℕ} (ha : Small i z a) (hn : Rough z n) : a.Coprime n :=
  Nat.coprime_of_dvd fun p hp hd hm => (hn p hp hm).not_ge (ha.smooth p hp hd)

theorem rough_mul {u v : ℕ} (hu : Rough z u) (hv : Rough z v) : Rough z (u * v) :=
  fun p hp hd => (hp.dvd_mul.mp hd).elim (hu p hp) (hv p hp)

theorem rough_prime (hp : p.Prime) (hl : z < p) : Rough z p := by
  intro q hq hd
  rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp hd]

end BeyondBox.BilliardTable
