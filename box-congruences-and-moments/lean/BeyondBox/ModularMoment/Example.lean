module

public import BeyondBox.ModularMoment.Cubic
public import BeyondBox.ModularMoment.Exact

/-!
# The twelfth and tenth moments at the square-root scale
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.ModularMoment

open scoped Pointwise

variable {ε C₀ L₂ L₃ C : ℝ} {p : ℕ} [Fact p.Prime]

/-- The coefficients of the two moment bounds are kept separate.
At square-root scale the tenth moment loses only two thirds of a
power after taking cube roots. -/
theorem cubic_example (H₂ : Estimate quadratic (fun _ _ => True) ε C₀ L₂)
    (H₃ : Estimate cubic (fun _ _ => True) ε C₀ L₃)
    (h₂ : 1 ≤ L₂) (h₃ : 1 ≤ L₃) (hc : 1 ≤ C)
    (A : Finset (ZMod p)) (ha : A.Nonempty)
    (hd : ((A+A).card:ℝ) ≤ C₀ * A.card) (hn : (A.card:ℝ)^2 ≤ C*p)
    (w : A → ℂ) :
    let a := fun x : A => (x:ZMod p)
    let N := (A.card:ℝ)
    moment cubic a w 6 ≤ L₃ * C^3 * N^ε * N * mass univ w ^ 6 ∧
    moment cubic a w 5 ≤ (L₂ * L₃^2 * C^8)^((1:ℝ)/3) *
      N^(ε + 2/3) * mass univ w ^ 5 := by
  intro a N
  have hp : 0 < N := Nat.cast_pos.mpr ha.card_pos
  obtain ⟨hl,hu⟩ := losses ha.card_pos hc hn
  have hm := mass_nonneg univ w
  have hc' := zero_le_one.trans hc
  have h₂' := zero_le_one.trans h₂
  have h₃' := zero_le_one.trans h₃
  have hb : moment cubic a w 6 ≤ L₃ * C^3 * N^ε * N * mass univ w ^ 6 := by
    have ht := H₃ p A ha hd trivial w 6
    rw [degree_three,Nat.sub_self,pow_zero,mul_one] at ht
    refine ht.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
      (by positivity : 0 ≤ L₃ * (A.card:ℝ)^ε)) (pow_nonneg hm 6)).trans_eq ?_)
    unfold N
    ring
  have hs : moment cubic a w 3 ≤ L₂ * N^ε * C^2 * mass univ w ^ 3 := by
    apply twist_bound
    intro v
    have ht := H₂ p A ha hd trivial v 3
    rw [degree_two,Nat.sub_self,pow_zero,mul_one] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl
      (by positivity)) (pow_nonneg (mass_nonneg _ _) _))
  refine ⟨hb,?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  refine (tenth cubic a w).trans ((mul_le_mul hs
    (pow_le_pow_left₀ (moment_nonneg _ _ _ _) hb 2) (sq_nonneg _) (by positivity)).trans_eq ?_)
  rw [mul_pow _ _ 3, mul_pow _ _ 3, ← Real.rpow_mul_natCast (by positivity : 0 ≤ L₂ * L₃^2 * C^8),
    ← Real.rpow_mul_natCast hp.le, show (1:ℝ)/3 * (3:ℕ) = 1 by norm_num,
    show (ε + (2:ℝ)/3) * (3:ℕ) = ε*(3:ℕ) + (2:ℕ) by ring,
    Real.rpow_one, Real.rpow_add hp, Real.rpow_natCast,
    Real.rpow_mul_natCast hp.le]
  ring

def sparse (i : Fin 3) := 2 ^ (i.val+1) - 1

theorem sparse_degree : (∑ i, sparse i) = 11 := by
  simp [Fin.sum_univ_succ,sparse]

theorem sparse_example {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (V : MappingIncidences R) (H : Estimate sparse (short sparse) ε C₀ L₃)
    (A : Finset R) (ha : A.Nonempty) (hd : ((A+A).card:ℝ) ≤ C₀ * A.card) :
    A.card^11 ≤ (solutions sparse A 11).card ∧
    ((solutions sparse A 11).card:ℝ) ≤ L₃ * (A.card:ℝ)^ε * (A.card:ℝ)^11 := by
  simpa only [sparse_degree, Nat.sub_self, pow_zero, mul_one] using
    solution_count V H A ha hd 11

end BeyondBox.ModularMoment
