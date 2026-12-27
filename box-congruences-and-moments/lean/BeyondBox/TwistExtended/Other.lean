module

public import BeyondBox.TwistExtended.Basic
public import BeyondBox.TwistExtended.Parallel
public import BeyondBox.TwistExtended.Intersection

/-!
# The modulus away from the branch of a zero vector
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistExtended

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open BeyondBox.TwistCensus.Branch BeyondBox.TwistEuler

variable {A B : ℤ} (hd : 4*A^3+27*B^2 ≠ 0) {x : Item hd}
  {v : Vec} (i : I A B)

def other (x : Item hd) (i : I A B) : ℕ :=
  ∏ p ∈ x.1.val.support,
    if p ∉ (colors hd).bad ∧ (x.1.val p).i ≠ index A B i then p^(x.1.val p).h else 1

theorem split (x : Item hd) :
    m x.1 = m0 x.1 * mi x.1 (index A B i) * other hd x i := by
  rw [m_eq,m0,mi,other,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  by_cases hp : p ∈ (colors hd).bad
  · simp [hp]
  · by_cases he : (x.1.val p).i = index A B i <;> simp [hp,he]

private theorem separation (hr : x.2.2 ∈ (colors hd).lift x.1 x.2.1)
    (hv : Span (u hd x) x.2.2 v) (hc : cross v (vec i) = 0)
    {p : ℕ} (hp : p ∈ x.1.val.support) (hu : p ∉ (colors hd).bad)
    (hi : (x.1.val p).i ≠ index A B i) :
    ((p^(x.1.val p).h:ℕ):ℤ)^2 ∣ v.1 ∧ ((p^(x.1.val p).h:ℕ):ℤ)^2 ∣ v.2 := by
  have hpp := (x.1.property _ hp).1
  have hk := State.h_pos (Finsupp.mem_support_iff.mp hp)
  have hm : p^(x.1.val p).h ∣ m x.1 := by
    rw [←m_factorization]
    exact (hpp.pow_dvd_iff_le_factorization (m_pos x.1).ne').mpr le_rfl
  have hm' := dvd_mul_of_dvd_left hm x.2.1
  have hs := (colors hd).lift_spec hr
  have ht := (colors hd).lift_mem hs |>.mp hr
  have hg := (colors hd).assignment_eq _ _ |>.mp ht
  have hpm : p ∈ (m x.1).primeFactors := by rwa [←support_eq]
  have he := hg p hpm hpm hu
  rw [down_trans (Nat.mem_primeFactors.mp hpm).2.1 (dvd_mul_right ..) hs] at he
  obtain ⟨hs',hw⟩ := residue_spec (pow_pos hpp.pos (x.1.val p).h) i
  refine intersection hd hpp hu hk (down_root hm' hs) hs' ?_
    (span_down hm' hs hv) (span_parallel (prim i) hc hw)
  intro heq
  have hb := dvd_pow_self p hk.ne'
  have hu' : down p x.2.2 = residue p i := by
    rw [← down_trans hb hm' hs,heq]
    exact (tag_eq (prim i) (down_root hb hs') (span_down hb hs' hw)).symm
  exact hi (he.trans ((paint_iff hd hpp hu (down_root (hb.trans hm') hs) i).mpr hu'))

theorem other_dvd (hr : x.2.2 ∈ (colors hd).lift x.1 x.2.1)
    (hv : Span (u hd x) x.2.2 v) (hc : cross v (vec i) = 0)
    (f : Vec → ℤ) (hf : f = Prod.fst ∨ f = Prod.snd) :
    (other hd x i:ℤ)^2 ∣ f v := by
  rw [other,← prod_filter,Nat.cast_prod,← prod_pow]
  apply prod_dvd_of_coprime
  · intro p hp t ht hne
    have hpc := (x.1.property p (mem_filter.mp hp).1).1
    have htc := (x.1.property t (mem_filter.mp ht).1).1
    have hh : IsCoprime (p:ℤ) (t:ℤ) := by
      apply Int.isCoprime_iff_nat_coprime.mpr
      simpa only [Int.natAbs_natCast] using (Nat.coprime_primes hpc htc).mpr hne
    simp only [Function.onFun,Nat.cast_pow]
    exact hh.pow.pow
  · intro p hp
    obtain ⟨hp,hu,hi⟩ := mem_filter.mp hp
    have H := separation hd i hr hv hc hp hu hi
    rcases hf with rfl|rfl
    · exact H.1
    · exact H.2

end BeyondBox.TwistExtended
