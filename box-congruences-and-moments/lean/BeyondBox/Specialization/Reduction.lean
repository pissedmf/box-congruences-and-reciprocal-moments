module

public import BeyondBox.Specialization.Prime
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# Reduction of one model with all tests inverted

One denominator can contain the norms of all the tests. Its permitted
size is much larger than the polynomial coefficient bound. It has
no effect on the upper exponent for the prime.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Specialization

variable {N M D a b : ℕ} {f : ℤ[X]}

abbrev Model (f : ℤ[X]) (N : ℕ) := Localization.Away (N : AdjoinRoot f)

theorem prime_count (hn : 0 < N) (hc : N ≤ M^(M^3)) :
    N.primeFactors.card ≤ M^4 := by
  have hl : 2 ^ N.primeFactors.card ≤ N := by
    rw [← prod_const]
    exact (prod_le_prod (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)).trans
      (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _))
  have hu : M^(M^3) ≤ 2^(M^4) := by
    rw [show M^4 = M * M^3 by ring,pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp (hl.trans (hc.trans hu))

theorem hom_of_root {p : ℕ} [Fact p.Prime] (he : ¬ p ∣ N)
    {z : ℤ} (hz : (p : ℤ) ∣ f.eval z) :
    Nonempty (Model f N →+* ZMod p) := by
  let i := Int.castRingHom (ZMod p)
  have hr : f.eval₂ i (i z) = 0 := by
    rw [eval₂_at_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz
  let g := AdjoinRoot.lift i (i z) hr
  have hu : IsUnit (g (N : AdjoinRoot f)) := by
    rw [map_natCast, isUnit_iff_ne_zero, ne_eq, ZMod.natCast_eq_zero_iff]
    exact he
  exact ⟨IsLocalization.Away.lift _ hu⟩

theorem reduce_model (hm : 4 ≤ M) (hm' : 16 * D^2 ≤ M)
    (ha : 4 < a) (hn : 0 < N) (hc : N ≤ M^(M^3))
    (hf : f.Monic) (hd : 0 < f.natDegree) (hd' : f.natDegree ≤ D)
    (hh : ∀ j < f.natDegree, (f.coeff j).natAbs ≤ M^b) :
    ∃ p : ℕ, p.Prime ∧ M^a < p ∧ p ≤ M^upperExp D a b ∧
       Nonempty (Model f N →+* ZMod p) := by
  obtain ⟨p,hp,hlo,hhi,he,z,hz⟩ :=
    good_prime hm hm' ha (prime_count hn hc) hf hd hd' hh
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p,hp,hlo,hhi,hom_of_root (fun h => he (Nat.mem_primeFactors.mpr
    ⟨hp,h,hn.ne'⟩)) hz⟩

end BeyondBox.Specialization
