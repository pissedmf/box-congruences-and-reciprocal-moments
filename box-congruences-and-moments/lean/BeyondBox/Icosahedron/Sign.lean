module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# The sign character and discriminant of a split quintic
-/

@[expose] public section

noncomputable section

open Polynomial Finset Equiv Equiv.Perm
open scoped Classical

namespace BeyondBox.Icosahedron

variable {K : Type*} [Field K]

/-- The alternating product, in one fixed order of the roots. -/
def delta (r : Fin 5 → K) : K := ∏ i, ∏ j ∈ Ioi i, (r i - r j)

theorem delta_map (r : Fin 5 → K) (σ : K →+* K) (π : Perm (Fin 5))
    (h : ∀ i, σ (r i) = r (π i)) : σ (delta r) = (π.sign : ℤ) * delta r := by
  simp only [delta, map_prod, map_sub, h]
  exact π.prod_Ioi_comp_eq_sign_mul_prod (f := fun i j => r i - r j)
    (fun _ _ => (neg_sub _ _).symm)

private theorem prod_derivatives (r : Fin 5 → K) :
    (∏ i, ∏ j ∈ univ.erase i, (r i - r j)) = delta r ^ 2 := by
  have hsplit (i : Fin 5) :
      (∏ j ∈ univ.erase i, (r i - r j)) =
        ((-1 : K) ^ (Iio i).card * ∏ j ∈ Iio i, (r j - r i)) *
          ∏ j ∈ Ioi i, (r i - r j) := by
    have h : univ.erase i = Iio i ∪ Ioi i := by
      ext j
      simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi, ne_iff_lt_or_gt]
    rw [h, prod_union (Finset.disjoint_left.mpr fun _ ha hb =>
      (not_lt_of_gt (mem_Iio.mp ha)) (mem_Ioi.mp hb))]
    congr 1
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl (fun _ _ => by simp)
  have hp : (∏ i : Fin 5, (-1 : K) ^ (Iio i).card) = 1 := by
    rw [prod_pow_eq_pow_sum, show ∑ i : Fin 5, (Iio i).card = 10 by decide]
    ring
  have hq : (∏ i, ∏ j ∈ Iio i, (r j - r i)) = delta r := by
    unfold delta
    apply prod_comm' (by simp)
  simp_rw [hsplit, prod_mul_distrib]
  rw [hp, one_mul, hq]
  exact (sq (delta r)).symm

theorem discr_eq_delta_sq {p : K[X]} (hp : p.Monic) (hn : p.natDegree = 5)
    (r : Fin 5 → K) (he : p = ∏ i, (X - C (r i))) : p.discr = delta r ^ 2 := by
  have hres := resultant_deriv (natDegree_pos_iff_degree_pos.mp (show 0 < p.natDegree by omega))
  have hder := natDegree_derivative_le p
  have hd : p.resultant p.derivative p.natDegree (p.natDegree - 1) = p.discr := by
    rw [hres, hn, hp.leadingCoeff]
    norm_num
  have heval (i : Fin 5) : p.derivative.eval (r i) =
      ∏ j ∈ univ.erase i, (r i - r j) := by
    rw [he, ← mul_prod_erase _ (fun j => X - C (r j)) (mem_univ i)]
    simp [derivative_mul, eval_prod]
  rw [← hd, ← prod_derivatives]
  have e := congrArg (fun q : K[X] => q.resultant p.derivative q.natDegree
    (p.natDegree - 1)) he
  rw [e]
  rw [resultant_prod_left _ _ _ _ (by simp) hder]
  refine prod_congr rfl fun i _ => ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hder, heval]

/-- If the discriminant is α² times the square of a nonzero scalar fixed by σ,
the sign of the permutation induced by σ gives its action on α. -/
theorem root_sign {p : K[X]} (hp : p.Monic) (hn : p.natDegree = 5)
    (r : Fin 5 → K) (he : p = ∏ i, (X - C (r i))) (σ : K →+* K) (π : Perm (Fin 5))
    (h : ∀ i, σ (r i) = r (π i)) {α b : K} (hd : p.discr = α ^ 2 * b ^ 2)
    (hb : b ≠ 0) (hσ : σ b = b) : σ α = (π.sign : ℤ) * α := by
  rw [discr_eq_delta_sq hp hn r he, ← mul_pow] at hd
  have e := delta_map r σ π h
  apply mul_right_cancel₀ hb
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with hh | hh
  · rw [hh, map_mul, hσ, ← mul_assoc] at e
    exact e
  · rw [hh, map_neg, map_mul, hσ, mul_neg, ← mul_assoc, neg_inj] at e
    exact e

end BeyondBox.Icosahedron
