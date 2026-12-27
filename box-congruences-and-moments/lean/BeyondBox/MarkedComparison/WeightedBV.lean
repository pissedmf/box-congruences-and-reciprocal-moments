module

public import BeyondBox.MarkedComparison.BV

/-!
# Centering the affine progression count before partial summation
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Real

def primeTest (n : ℕ) : ℝ := if n.Prime then 1 else 0

def classTest (d : ℕ) (s : ℤ) (e n : ℕ) : ℝ :=
  if n.Prime ∧ bad d s e n then 1 else 0

def centeredTest (d : ℕ) (s : ℤ) (e n : ℕ) : ℝ :=
  classTest d s e n - primeTest n / Nat.totient e

theorem sum_centered (d : ℕ) (s : ℤ) (e t : ℕ) :
    ∑ n ∈ Icc 2 t, centeredTest d s e n = discrepancy (primesTo t) d s e := by
  have hs : (Icc 2 t).filter Nat.Prime = primesTo t := by
    ext n
    simp only [primesTo,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1.2⟩,h.2⟩,fun h => ⟨⟨h.2.two_le,h.1.2⟩,h.2⟩⟩
  simp only [centeredTest, classTest, primeTest, sum_sub_distrib, ← sum_div,
    ← sum_filter, ← filter_filter, hs, sum_const, nsmul_eq_mul, mul_one]
  rfl

def moduli (N d : ℕ) (s : ℤ) := (Icc 1 N).filter (fun e => e.Coprime (d * s.natAbs))

/-- Bounds for independent reduced classes supplied by maximal BV for theta,
a prime number theorem remainder and a reciprocal totient sum. -/
structure ThetaInput (s : ℤ) (r N : ℕ) (B : ℝ) where
  err : ℕ → ℝ
  pnt : ℝ
  pos : 0 ≤ pnt
  nonneg : ∀ e, 0 ≤ err e
  total : ∑ e ∈ Icc 1 N, (err e + pnt / e.totient) ≤ ((r:ℝ)*B/2) * log 2
  mass : ∀ t ≤ 2*r, |weightedPrefix primeTest t - (t:ℝ)| ≤ pnt
  classBound : ∀ d : ℕ, 0 < d → ∀ e ∈ moduli N d s, ∀ t ≤ 2*r,
    |weightedPrefix (classTest d s e) t - (t:ℝ) / e.totient| ≤ err e

namespace ThetaInput

variable {s : ℤ} {r N : ℕ} {B : ℝ} (I : ThetaInput s r N B)

theorem centered {d e t : ℕ} (hd : 0 < d) (he : e ∈ moduli N d s) (ht : t ≤ 2*r) :
    |weightedPrefix (centeredTest d s e) t| ≤ I.err e + I.pnt / e.totient := by
  have h :
      weightedPrefix (centeredTest d s e) t =
      (weightedPrefix (classTest d s e) t - (t:ℝ) / e.totient) -
      (weightedPrefix primeTest t - (t:ℝ)) / e.totient := by
    unfold weightedPrefix centeredTest
    simp only [mul_sub, ← mul_div_assoc, sum_sub_distrib, ← sum_div]
    rw [sub_div]
    ring
  rw [h]
  refine (abs_sub _ _).trans (add_le_add (I.classBound _ hd _ he _ ht) ?_)
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg e.totient : (0:ℝ) ≤ e.totient)]
  exact div_le_div_of_nonneg_right (I.mass _ ht) (Nat.cast_nonneg _)

include I in
theorem prefixes : PrefixBV s r N B := by
  intro d hd t ht
  let f (e : ℕ) := I.err e + I.pnt / e.totient
  have hp (e : ℕ) : 0 ≤ f e := add_nonneg (I.nonneg _) (div_nonneg I.pos (Nat.cast_nonneg _))
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  calc
    _ ≤ ∑ e ∈ moduli N d s, f e / log 2 := by
      refine sum_le_sum fun e he => ?_
      change |discrepancy (primesTo t) d s e| ≤ _
      rw [← sum_centered]
      exact abel_prime_count (hp e) fun u hu => I.centered hd he (hu.trans ht)
    _ ≤ _ := by
      rw [← sum_div, div_le_iff₀ hl]
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e _ _ => hp e)).trans I.total

end ThetaInput

end BeyondBox.MarkedComparison
