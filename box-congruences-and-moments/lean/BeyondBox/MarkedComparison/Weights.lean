module

public import BeyondBox.MarkedComparison.SieveProducts

/-!
# The sifted and truncated integer weights
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

def cramer (S : Finset ℕ) : ℝ := ∏ q ∈ S, (q : ℝ) / (q - 1 : ℝ)

def sift (S : Finset ℕ) (s : ℤ) (n : ℕ) : ℝ :=
  if ∀ q ∈ S, ¬(q : ℤ) ∣ shift s n then cramer S else 0

def localWeight (q n : ℕ) : ℝ :=
  if q ∣ n then (q : ℝ) / (q - 1 : ℝ) else 1 - density q ^ 2

def model (S : Finset ℕ) (s : ℤ) (n : ℕ) : ℝ :=
  if n.Coprime s.natAbs then ∏ q ∈ S, localWeight q (n * s.natAbs) else 0

theorem cramer_nonneg {S : Finset ℕ} (hs : ∀ q ∈ S, q.Prime) : 0 ≤ cramer S := by
  refine prod_nonneg fun q hq => div_nonneg (by positivity) (sub_nonneg.mpr ?_)
  exact_mod_cast (hs q hq).one_lt.le

private theorem local_eq {q n : ℕ} (hq : q.Prime) :
    (q : ℝ) / (q - 1 : ℝ) * (if ¬q ∣ n then 1 - density q else 1) = localWeight q n := by
  have hq' : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have h : (q : ℝ) - 1 ≠ 0 := by linarith
  by_cases hd : q ∣ n
  · simp [hd, localWeight]
  · simp only [hd, not_false_eq_true, ite_true, localWeight, ite_false, density]
    field_simp
    ring

theorem model_eq {S : Finset ℕ} {s : ℤ} {d : ℕ} (hs : ∀ q ∈ S, q.Prime)
    (hds : d.Coprime s.natAbs) :
    model S s d = cramer S * ∏ q ∈ active S d s, (1 - density q) := by
  rw [model, ite_eq_left hds, cramer, active, prod_filter, ← prod_mul_distrib]
  exact prod_congr rfl fun q hq => (local_eq (hs q hq)).symm

theorem model_ignore_prime {S : Finset ℕ} {s : ℤ} {p : ℕ} (d : ℕ)
    (hs : ∀ q ∈ S, q.Prime) (hp : p.Coprime s.natAbs) (hf : ∀ q ∈ S, ¬q ∣ p) :
    model S s (d * p) = model S s d := by
  have he : (d * p).Coprime s.natAbs ↔ d.Coprime s.natAbs :=
    Nat.coprime_mul_iff_left.trans ⟨And.left, fun h => ⟨h, hp⟩⟩
  simp only [model, he]
  split
  · refine prod_congr rfl fun q hq => ?_
    simp only [localWeight, (hs q hq).dvd_mul, hf q hq, or_false]
  · rfl

theorem sift_active {S : Finset ℕ} {s : ℤ} {p d : ℕ}
    (hs : ∀ q ∈ S, q.Prime) (hds : d.Coprime s.natAbs) (hf : ∀ q ∈ S, ¬q ∣ p) :
    sift S s (d * p) = if ∀ q ∈ active S d s, ¬bad d s q p then cramer S else 0 := by
  unfold sift
  congr 1
  apply propext
  constructor
  · exact fun h q hq => h q (mem_filter.mp hq).1
  · intro h q hq hd
    have hprime := hs q hq
    apply h q _ hd
    refine mem_filter.mpr ⟨hq, ?_⟩
    intro hv
    have hcop (h₁ : q ∣ d) (h₂ : q ∣ s.natAbs) :=
      hprime.not_dvd_one (hds.gcd_eq_one ▸ Nat.dvd_gcd h₁ h₂)
    rw [shift] at hd
    rcases hprime.dvd_mul.mp hv with h₁ | h₂
    · have hm : (q : ℤ) ∣ ((d * p : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left h₁ _)
      exact hcop h₁ (Int.natCast_dvd.mp ((dvd_add_right hm).mp hd))
    · have hh : (q : ℤ) ∣ s := Int.natCast_dvd.mpr h₂
      have hm := Int.natCast_dvd_natCast.mp ((dvd_add_left hh).mp hd)
      exact hcop ((hprime.dvd_mul.mp hm).resolve_right (hf q hq)) h₂

theorem both_zero {S : Finset ℕ} {s : ℤ} {d p : ℕ}
    (hS : ∀ q : ℕ, q.Prime → q ∣ s.natAbs → q ∈ S) (hds : ¬d.Coprime s.natAbs) :
    sift S s (d*p) = 0 ∧ model S s (d*p) = 0 := by
  obtain ⟨q, hq, h₁, h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hds
  constructor
  · refine ite_eq_right ?_
    intro h
    exact h q (hS q hq h₂) (dvd_add (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left h₁ _))
      (Int.natCast_dvd.mpr h₂))
  · simp [model, Nat.coprime_mul_iff_left, hds]

end BeyondBox.MarkedComparison
