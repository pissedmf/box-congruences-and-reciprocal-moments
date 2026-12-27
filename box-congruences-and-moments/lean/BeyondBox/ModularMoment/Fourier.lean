module

public import BoxMoments.Analysis.Profile

/-!
# Weighted Fourier identities for simultaneous power sums
-/

@[expose] public section

noncomputable section

open Finset BoxMoments ComplexConjugate
open scoped Classical

namespace BeyondBox.ModularMoment

variable {t p s : ℕ} {α R : Type*} [Fintype α]

/-- Vector of power sums for an indexed list. The same indices carry
unchanged weights across specialization. -/
def values [CommSemiring R] (k : Fin t → ℕ) (a : α → R) (x : Fin s → α) :
    Fin t → R := fun j => ∑ i, a (x i) ^ k j

/-- One amplitude per ordered tuple. -/
def wt (w : α → ℂ) (x : Fin s → α) := ∏ i, w (x i)

/-- The weighted count on exact equations, retaining both tuple orders. -/
def matching [CommSemiring R] (k : Fin t → ℕ) (a : α → R) (w : α → ℂ) (s : ℕ) : ℂ :=
  ∑ x : Fin s → α, ∑ y : Fin s → α,
    if values k a x = values k a y then wt w x * conj (wt w y) else 0

variable [NeZero p]

def polyWave (k : Fin t → ℕ) (a : α → ZMod p) (w : α → ℂ) (u : Fin t → ZMod p) : ℂ :=
  ∑ x, w x * ZMod.stdAddChar (∑ j, a x ^ k j * u j)

/-- Counting measure on the list and probability measure on frequencies. -/
def moment (k : Fin t → ℕ) (a : α → ZMod p) (w : α → ℂ) (s : ℕ) : ℝ :=
  (∑ u, ‖polyWave k a w u‖ ^ (2*s)) / (p : ℝ)^t

theorem polyWave_pow (k : Fin t → ℕ) (a : α → ZMod p) (w : α → ℂ)
    (u : Fin t → ZMod p) (s : ℕ) :
    polyWave k a w u ^ s =
      ∑ x : Fin s → α, wt w x * ZMod.stdAddChar (∑ j, values k a x j * u j) := by
  have h := Fintype.prod_sum (fun (_ : Fin s) (x : α) =>
    w x * ZMod.stdAddChar (∑ j, a x ^ k j * u j))
  rw [prod_const, card_univ, Fintype.card_fin] at h
  refine h.trans (sum_congr rfl fun x _ => ?_)
  rw [prod_mul_distrib, ← char_additive]
  simp only [wt, values, sum_mul]
  rw [sum_comm]

/-- The scalar character sum in the box library tensorizes with no
restriction on the number of equations. -/
theorem vector_character_sum (x : Fin t → ZMod p) :
    ∑ u : Fin t → ZMod p, ZMod.stdAddChar (∑ j, x j * u j) =
      if x = 0 then (p : ℂ)^t else 0 := by
  simp_rw [char_additive]
  rw [← Fintype.prod_sum (fun j (z : ZMod p) => ZMod.stdAddChar (x j * z))]
  simp_rw [character_sum]
  split_ifs with h
  · simp [h]
  · obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra! h'
      exact h (funext h')
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

theorem vector_cross (x y : Fin t → ZMod p) (a b : ℂ) :
    ∑ u : Fin t → ZMod p, (a * ZMod.stdAddChar (∑ j, x j * u j)) *
        conj (b * ZMod.stdAddChar (∑ j, y j * u j)) =
      if x = y then (p : ℂ)^t * (a * conj b) else 0 := by
  calc
    _ = (a * conj b) * ∑ u : Fin t → ZMod p,
          ZMod.stdAddChar (∑ j, (x-y) j * u j) := by
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      simp only [Pi.sub_apply,sub_mul,sum_sub_distrib]
      rw [sub_eq_add_neg,
        map_mul (starRingEnd ℂ), AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
      ring
    _ = _ := by
      simp only [vector_character_sum, sub_eq_zero]
      split <;> ring

theorem moment_eq_matching (k : Fin t → ℕ) (a : α → ZMod p) (w : α → ℂ) (s : ℕ) :
    (moment k a w s : ℂ) = matching k a w s := by
  unfold moment matching
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    div_eq_iff (pow_ne_zero t (NeZero.ne (p : ℂ))), mul_comm _ ((p : ℂ)^t)]
  have he (v : ℂ) : ‖v‖ ^ (2*s) = ‖v^s‖ ^ 2 := by rw [mul_comm, pow_mul, norm_pow]
  simp only [he, polyWave_pow,
    Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [vector_cross, mul_ite, mul_zero]

theorem matching_eq_profile [CommSemiring R] [Fintype R] [DecidableEq R]
    (k : Fin t → ℕ) (a : α → R) (w : α → ℂ) (s : ℕ) :
    matching k a w s =
      (mass univ (profile (univ : Finset (Fin s → α)) (values k a) (wt w)) : ℂ) := by
  unfold matching
  rw [← sum_fiberwise univ (values (s := s) k a)]
  simp only [mass, profile, fibre, Complex.ofReal_sum, Complex.ofReal_pow,
    ← Complex.mul_conj', map_sum, sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun x hx => ?_
  rw [sum_filter]
  simp only [(mem_filter.mp hx).2, eq_comm]

/-- Orthogonality in the squared profile norm used in the weighted proof. -/
theorem moment_eq_profile (k : Fin t → ℕ) (a : α → ZMod p) (w : α → ℂ) (s : ℕ) :
    moment k a w s =
      mass univ (profile (univ : Finset (Fin s → α)) (values k a) (wt w)) := by
  apply Complex.ofReal_injective
  rw [moment_eq_matching, matching_eq_profile]

end BeyondBox.ModularMoment
