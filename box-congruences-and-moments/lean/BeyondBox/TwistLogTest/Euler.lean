module

public import BeyondBox.TwistLogTest.LocalWeight

/-!
# An elementary finite lower bound for the split Euler product
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLogTest


lemma wt_le_one {p : ℕ} (hp : 0 < p) : wt p ≤ 1 :=
  div_le_self zero_le_one (by exact_mod_cast (show 1 ≤ p from hp))

lemma splitWeight_nonneg {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) : 0 ≤ splitWeight p := by
  rw [splitWeight_eq hp hp2]
  positivity

private lemma exclude_prime {p : ℕ} (hp : p.Prime) (W Y : ℕ) :
    (∑ m ∈ pool W Y, wt m) * (1-wt p) ≤ ∑ m ∈ pool (W*p) Y, wt m := by
  have he : pool (W*p) Y = (pool W Y).filter fun m => ¬p ∣ m := by
    ext m
    rw [mem_pool,mem_filter,mem_pool,Nat.coprime_mul_iff_right,
      ← hp.coprime_iff_not_dvd,show p.Coprime m ↔ m.Coprime p from Nat.coprime_comm]
    tauto
  rw [he]
  linarith [pool_multiples_le hp.pos W Y,
    sum_filter_add_sum_filter_not (pool W Y) (p ∣ ·) wt]

private lemma exclude_primes {s : Finset ℕ} (h : ∀ p ∈ s, p.Prime) (W Y : ℕ) :
    (∑ m ∈ pool W Y, wt m) * (∏ p ∈ s, (1-wt p)) ≤
      ∑ m ∈ pool (W*∏ p ∈ s, p) Y, wt m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpr := h p (mem_insert_self _ _)
    have hs := ih fun q hq => h q (mem_insert_of_mem hq)
    rw [prod_insert hp,prod_insert hp,mul_comm p,mul_comm (1-wt p),
      ← mul_assoc,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr (wt_le_one hpr.pos))).trans
      (exclude_prime hpr _ _)

def largeSplit (Y : ℕ) : Finset ℕ := (Icc 1001 Y).filter Nat.Prime

theorem inverse_product_lower {W : ℕ} (hW : SmallMod W) (y : ℕ) :
    (Real.log (y+1:ℕ)/W) * (∏ p ∈ largeSplit (W*y), (1-wt p)) ≤ 1 := by
  let s := largeSplit (W*y)
  have hs : ∀ p ∈ s, p.Prime := fun _ h => (mem_filter.mp h).2
  have hn : 0 ≤ ∏ p ∈ s, (1-wt p) :=
    prod_nonneg fun p hp => sub_nonneg.mpr (wt_le_one (hs p hp).pos)
  refine ((mul_le_mul_of_nonneg_right (pool_lower hW.pos y) hn).trans
    (exclude_primes hs W (W*y))).trans ?_
  have hsub : pool (W*∏ p ∈ s, p) (W*y) ⊆ {1} := by
    intro m hm
    obtain ⟨hm0,hmy,hcop⟩ := mem_pool.mp hm
    rw [mem_singleton]
    by_contra hh
    have hp := Nat.minFac_prime hh
    have hd := Nat.minFac_dvd m
    have hw := hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd hcop)
    by_cases ht : m.minFac ≤ 1000
    · exact hw (dvd_mul_of_dvd_left (hW.dvd hp.pos ht) _)
    · have hm' : m.minFac ∈ s := mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega,(Nat.le_of_dvd hm0 hd).trans hmy⟩,hp⟩
      exact hw (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p => p) hm') _)
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => wt_nonneg i)).trans_eq
    (by simp [wt])

def corrected (p : ℕ) := (1+splitWeight p)*(1-wt p)^4

private lemma corrected_lower {p : ℕ} (hp : p.Prime) (hp' : 1000 < p) :
    1-24*wt p^2 ≤ corrected p := by
  have hp2 : 2 < p := by omega
  have hu := (splitWeight_bounds hp hp2).1
  have hl : 1+4*wt p-8*wt p^2 ≤ 1+splitWeight p := by
    rw [wt,div_pow,one_pow]
    linarith [show 4/(p:ℝ) = 4*(1/p) by ring,show 8/(p:ℝ)^2 = 8*(1/(p:ℝ)^2) by ring]
  have hw : wt p ≤ 1/4 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast (show 4 ≤ p by omega))
  have hh : 1-4*wt p ≤ (1-wt p)^4 := by
    have h := one_add_mul_le_pow (show -2 ≤ -wt p by linarith) 4
    rw [← sub_eq_add_neg] at h
    norm_num at h
    linarith
  refine le_trans ?_ (mul_le_mul hl hh (by linarith)
    (add_nonneg zero_le_one (splitWeight_nonneg hp hp2)))
  linarith [pow_nonneg (wt_nonneg p) 3]

lemma corrected_prod {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 1000 < p) :
    1 - 24 * (∑ p ∈ s, wt p ^ 2) ≤ ∏ p ∈ s, corrected p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    obtain ⟨hp1,hp2⟩ := hs p (mem_insert_self _ _)
    have hs' := fun q hq => hs q (mem_insert_of_mem hq)
    have h1 := wt_sq_sum_le (s := s) fun q hq => (hs' q hq).2
    have h2 : 0 ≤ ∑ q ∈ s, wt q ^ 2 := sum_nonneg fun q _ => sq_nonneg _
    have h3 : 0 ≤ corrected p := mul_nonneg (add_nonneg zero_le_one
      (splitWeight_nonneg hp1 (by omega))) (by positivity)
    rw [sum_insert hp,prod_insert hp]
    refine le_trans ?_ (mul_le_mul (corrected_lower hp1 hp2) (ih hs') (by linarith) h3)
    linarith [mul_nonneg (sq_nonneg (wt p)) h2]

/-- Harmonic growth alone supplies the required direction of Mertens' product bound. -/
theorem split_product_lower {W : ℕ} (hW : SmallMod W) (y : ℕ) :
    (Real.log (y+1:ℕ)/W)^4 / 2 ≤ ∏ p ∈ largeSplit (W*y), (1+splitWeight p) := by
  let s := largeSplit (W*y)
  let P := ∏ p ∈ s, (1+splitWeight p)
  let D := ∏ p ∈ s, (1-wt p)
  let L := Real.log (y+1:ℕ)/W
  have hs : ∀ p ∈ s, p.Prime ∧ 1000 < p := fun _ h =>
    ⟨(mem_filter.mp h).2,(mem_Icc.mp (mem_filter.mp h).1).1⟩
  have hp : 0 ≤ P := prod_nonneg fun i hi => add_nonneg zero_le_one
    (splitWeight_nonneg (hs i hi).1 (by have := (hs i hi).2; omega))
  have hd : 0 ≤ D := prod_nonneg fun i hi => sub_nonneg.mpr (wt_le_one (hs i hi).1.pos)
  have hl : 0 ≤ L := div_nonneg (Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ y+1 by omega))) (Nat.cast_nonneg _)
  have hc : 1/2 ≤ P * D^4 := by
    have h := corrected_prod hs
    simp only [corrected,prod_mul_distrib,Finset.prod_pow] at h
    change _ ≤ P * D^4 at h
    linarith [wt_sq_sum_le (s := s) fun p h => (hs p h).2]
  calc
    _ = 1/2 * L^4 := by unfold L; ring
    _ ≤ P*D^4 * L^4 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = P*(L*D)^4 := by ring
    _ ≤ P := mul_le_of_le_one_right hp (pow_le_one₀ (mul_nonneg hl hd)
      (inverse_product_lower hW y))

end BeyondBox.TwistLogTest
