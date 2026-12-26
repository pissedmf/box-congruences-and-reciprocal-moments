module

public import BeyondBox.Curves.Fibres

/-!
# Amplification with a weighted exceptional locus

A bound B^e per fixed sum becomes a bound of order B times the e-th
root of the number of values. The exceptional term is paid exactly
once, using only an upper bound for the mass of a single parameter.
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.Curves

open scoped Pointwise

def root (e : ℕ) (x : ℝ) := x ^ ((e : ℝ)⁻¹)

theorem absorb {x B C N R : ℝ} {n : ℕ} (hx : 0 ≤ x) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hn : 0 ≤ N) (hr : 0 ≤ R)
    (h : x^(n+1) ≤ C * N * B^(n+1) + R*x^n) :
    x ≤ root (n+1) (2*C) * B * root (n+1) N + 2*R := by
  unfold root
  by_cases hsm : x ≤ 2 * R
  · exact hsm.trans (le_add_of_nonneg_left (by positivity))
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  refine le_of_pow_le_pow_left₀ (Nat.succ_ne_zero n) (by positivity) ?_
  rw [mul_pow,mul_pow,Real.rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero _),
    Real.rpow_inv_natCast_pow hn (Nat.succ_ne_zero _)]
  have ht := mul_le_mul_of_nonneg_right (le_of_not_ge hsm) (pow_nonneg hx n)
  rw [pow_succ x] at h ⊢
  simp only [Nat.succ_eq_add_one] at *
  linarith only [h,ht]

variable {α H : Type*} [Fintype α] [AddCommGroup H] [DecidableEq H]
  {n k : ℕ} {W B C N : ℝ}

universe v

theorem amplify (n k : ℕ) :
    ∃ b : ℕ, ∀ (L : Type v) [Field L], (∀ m : ℕ, 0 < m → m ≤ b → (m : L) ≠ 0) →
    ∀ (P : L[X]), P.natDegree = n+1 →
    ∀ (u : α → L) (v : α → H) (S : Finset H) (W B C N : ℝ),
      0 ≤ W → Grid.Mass u W → 0 ≤ B → 0 ≤ C → 0 ≤ N →
      (∀ x : Fin (n+1) → α, fibreSum v x ∈ S) →
      (S.card : ℝ) ≤ C * N → Slices P k (n+1) u v (B^(n+1)) →
      (Fintype.card α : ℝ) ≤ root (n+1) (2*C) * B * root (n+1) N + 2 * (b * W) := by
  obtain ⟨b,hb⟩ := all_degrees n k
  refine ⟨b,?_⟩
  intro L hL hp P hd u v S W B C N hw hu hB hC hn hs hS hc
  obtain ⟨Q,hq,hq',hj⟩ := hb L hp P hd
  have hm := moments hw hu (by positivity) hs hc hq hj
  refine absorb (Nat.cast_nonneg _) hB hC hn (by positivity) (hm.trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_right hS (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq') hw)
      (by positivity))

/-- The weighted form of the curve estimate for a linear observation. -/
theorem measured (n k : ℕ) {G : Type*} [AddCommGroup G] [DecidableEq G] :
    ∃ b : ℕ, ∀ (L : Type v) [Field L], (∀ m : ℕ, 0 < m → m ≤ b → (m : L) ≠ 0) →
    ∀ (P : L[X]), P.natDegree = n+1 →
    ∀ (u : α → L) (v : α → H) (S : Finset G) (l : G →+ H) (K W B : ℝ),
      0 ≤ W → Grid.Mass u W → 0 ≤ B → 0 ≤ K → S.Nonempty →
      ((S+S).card : ℝ) ≤ K * S.card → (∀ x, v x ∈ S.image l) →
      Slices P k (n+1) u v (B^(n+1)) →
      (Fintype.card α : ℝ) ≤ root (n+1) (2*K^(n+2)) * B * root (n+1) (S.image l).card +
        2 * (b * W) := by
  obtain ⟨b,hb⟩ := amplify (α := α) (H := H) n k
  refine ⟨b,?_⟩
  intro L hL hp P hd u v S l K W B hw hu hB hK hs hdbl hv hc
  exact hb L hp P hd u v _ W B _ _ hw hu hB (by positivity) (by positivity)
    (sum_observed hv) (measured_growth hs hdbl l (n+1)) hc

end BeyondBox.Curves
