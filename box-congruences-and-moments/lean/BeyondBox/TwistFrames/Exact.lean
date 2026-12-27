module

public import BeyondBox.TwistFrames.Absolute
public import BeyondBox.TwistFrames.Steps

/-!
# Agreement of the arithmetic sieve with the exact local profile weight
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections

open BeyondBox.TwistEuler

variable {n : ℕ} {A B : ℤ} {J : Finset (Fin (n+1))} (D : Colors A B J)

namespace Colors

variable (q : P n D.bad)

private theorem z0_multipliable (hd : 4*A^3+27*B^2 ≠ 0) :
    Multipliable (z0 D.r (R A B) D.bad) := by
  have hs : Summable (fun p => z0 D.r (R A B) D.bad p - 1) := by
    refine Summable.of_norm_bounded_eventually_nat
      (((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)).mul_left 5) ?_
    filter_upwards [eventually_gt_atTop (D.bad.sup id)] with p hp
    by_cases hpr : p.Prime
    · have hne : p ∉ D.bad := fun hmem => hp.not_ge (le_sup (f := id) hmem)
      simpa only [Real.norm_eq_abs, inv_pow] using (D.bounds hd).zero_error hpr hne
    · simp [z0,hpr]
  refine (Real.multipliable_one_add_of_summable hs).congr (fun _ => ?_)
  ring

theorem mass_identity (hd : 4*A^3+27*B^2 ≠ 0) :
    a D.r (R A B) q = D.weighted q 1 * ∏' p, (1 - D.ratio q p) := by
  have hs : Multipliable (fun p => 1 - D.ratio q p) :=
    multipliable_one_sub_of_summable (D.ratio_summable q hd).norm
  have hp := primitive_prod.mul hs.hasProd
  rw [a,product_compare (D.z0_multipliable hd) hp q.val.support
    (fun p => TwistEuler.localA D.r (R A B) D.bad p (q.val p))
    (fun p => (p:ℝ)^(q.val p).h * D.atom q p (q.val p).h)
    (D.assigned q hd) (D.unassigned q),prod_mul_distrib,D.weighted_base,←support_eq]
  have hm : ∏ p ∈ q.val.support, (p:ℝ)^(q.val p).h = m q := by
    exact_mod_cast (m_eq q).symm
  rw [hm]
  simp_rw [m_factorization]
  ring

def exact_density (hd : 4*A^3+27*B^2 ≠ 0) :
    Density (D.weighted q) (a D.r (R A B) q) where
  base := D.weighted q 1
  ratio := D.ratio q
  nonprime := fun _ hp => ite_eq_right hp
  summable_ratio := D.ratio_summable q hd
  lift := fun _ hk => D.weighted_lift q hk
  exact_mass := D.mass_identity q hd
  nonneg := D.weighted_nonneg q
  summable := D.weighted_summable q hd

end Colors

end BeyondBox.TwistFrames
