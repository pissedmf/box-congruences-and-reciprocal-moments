module

public import BeyondBox.ModularMoment.Transition

/-!
# The interval obstruction and positivity on exact equations
-/

@[expose] public section

noncomputable section

open Finset BoxMoments ComplexConjugate
open scoped Classical

namespace BeyondBox.ModularMoment

variable {α : Type*} [Fintype α] {t p : ℕ} [NeZero p]


/-- At s = 5, the elementary interval obstruction costs at most a
constant times the diagonal when the square of the length is O(p). -/
theorem tenth_test {N : ℕ} {C : ℝ} (hc : 1 ≤ C) (hn : 0 < N) (hp : (N:ℝ)^2 ≤ C*p) :
    (N:ℝ)^4 * loss cubic N p ≤ C^3 * (N:ℝ)^5 := by
  exact (mul_le_mul_of_nonneg_left (losses hn hc hp).2
    (by positivity : (0:ℝ) ≤ (N:ℝ)^4)).trans_eq (by ring)

/-- The image is finite even when the ambient coefficient ring is infinite. -/
theorem exact_profile {R : Type*} [CommSemiring R] [DecidableEq R]
    (k : Fin t → ℕ) (a : α → R) (w : α → ℂ) (s : ℕ) :
    let f := values (s:=s) k a
    matching k a w s = (mass (univ.image f) (profile univ f (wt w)) : ℂ) := by
  intro f
  have h (x : Fin s → α) (hx : x ∈ univ) : f x ∈ univ.image f := mem_image_of_mem f hx
  unfold matching
  rw [← sum_fiberwise_of_maps_to h]
  simp only [mass,profile,fibre,Complex.ofReal_sum,Complex.ofReal_pow,
    ← Complex.mul_conj',map_sum,sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun x hx => ?_
  rw [sum_filter]
  simp only [show values k a x = u from (mem_filter.mp hx).2,f,eq_comm]

theorem exact_nonnegative {R : Type*} [CommSemiring R]
    (k : Fin t → ℕ) (a : α → R) (w : α → ℂ) (s : ℕ) :
    ∃ J : ℝ, matching k a w s = (J:ℂ) ∧ 0 ≤ J :=
  ⟨_,exact_profile k a w s,mass_nonneg _ _⟩

end BeyondBox.ModularMoment
