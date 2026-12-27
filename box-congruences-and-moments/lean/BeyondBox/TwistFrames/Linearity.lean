module

public import BeyondBox.TwistFrames.Assignments

/-!
# Projective colors force an integral linear divisor
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections

open BeyondBox.TwistEuler

variable {n : ℕ} {A B : ℤ} {J : Finset (Fin (n+1))} (D : Colors A B J)

namespace Colors

theorem linear_power {i : Fin (n+1)} (hi : i ∈ J) :
    ∃ a b : ℤ, ∀ u : ℕ, ∀ v : Vec, VPrim v → 0 < Q A B v → 0 < u →
      u^2 ∣ (Q A B v).natAbs →
      a*v.1+b*v.2 ≠ 0 ∧ ((mi (D.assignment u (tag A B u v)) i:ℤ)^2 ∣ a*v.1+b*v.2) := by
  obtain ⟨a,b,hab⟩ := D.linear i hi
  refine ⟨a,b,fun u v hv hq hu hd => ⟨(hab v hv hq).1,?_⟩⟩
  let r := tag A B u v
  let q := D.assignment u r
  obtain ⟨hm,hf⟩ := D.assignment_spec hu r
  change m q = u at hm
  obtain ⟨hr,hv'⟩ := tag_spec hv hu hd
  change (mi q i:ℤ)^2 ∣ _
  rw [mi,← prod_filter, Nat.cast_prod,← prod_pow]
  apply prod_dvd_of_coprime
  · intro p hp t ht hne
    have hpc := (q.property p (mem_filter.mp hp).1).1
    have htc := (q.property t (mem_filter.mp ht).1).1
    have hc : IsCoprime (p:ℤ) (t:ℤ) := by
      apply Int.isCoprime_iff_nat_coprime.mpr
      simpa only [Int.natAbs_natCast] using (Nat.coprime_primes hpc htc).mpr hne
    simp only [Function.onFun,Nat.cast_pow]
    exact hc.pow.pow
  · intro p hp
    obtain ⟨hp,hs,hi'⟩ := mem_filter.mp hp
    have hpp := (q.property p hp).1
    have hpos := State.h_pos (Finsupp.mem_support_iff.mp hp)
    have hg : p^(q.val p).h ∣ u := by
      rw [←hm,←m_factorization]
      exact (hpp.pow_dvd_iff_le_factorization (m_pos q).ne').mpr le_rfl
    have hpu := dvd_trans (dvd_pow_self _ hpos.ne') hg
    have hi'' : D.color p (down p r) = i :=
      (hf p (Nat.mem_primeFactors.mpr ⟨hpp,hpu,hu.ne'⟩) hs).symm.trans hi'
    rw [Nat.cast_pow,← pow_mul,mul_comm _ 2]
    exact (hab v hv hq).2 p hpp hs _ hpos _ (down_root hg hr)
      (by rw [down_trans (dvd_pow_self _ hpos.ne') hg hr]; exact hi'') (span_down hg hr hv')

theorem linear_bound :
    ∃ C : ℝ, ∀ u : ℕ, ∀ v : Vec, VPrim v → 0 < Q A B v → 0 < u →
      u^2 ∣ (Q A B v).natAbs → ∀ i ∈ J,
      (mi (D.assignment u (tag A B u v)) i:ℝ)^2 ≤ C * H v := by
  choose! a b hab using fun i hi => D.linear_power (i := i) hi
  let c := fun i => |(a i:ℝ)| + |(b i:ℝ)|
  refine ⟨∑ i ∈ J, c i, fun u v hv hq hu hd i hi => ?_⟩
  obtain ⟨hn,he⟩ := hab i hi u v hv hq hu hd
  have hb : (mi (D.assignment u (tag A B u v)) i:ℤ)^2 ≤ |a i*v.1+b i*v.2| := by
    apply Int.le_of_dvd (abs_pos.mpr hn)
    rcases abs_choice (a i*v.1+b i*v.2) with h | h
    · rwa [h]
    · rwa [h,dvd_neg]
  have hb' : (mi (D.assignment u (tag A B u v)) i:ℝ)^2 ≤
      |(a i:ℝ)*v.1+(b i:ℝ)*v.2| := by exact_mod_cast hb
  have hs : c i ≤ ∑ j ∈ J, c j := single_le_sum (f:=c) (fun _ _ => by unfold c; positivity) hi
  refine (hb'.trans (abs_add_le _ _)).trans ?_
  rw [abs_mul,abs_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs
    (show 0 ≤ H v from (abs_nonneg _).trans (le_max_left _ _)))
  unfold c
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (le_max_right ..) (abs_nonneg _))

end Colors

end BeyondBox.TwistFrames
