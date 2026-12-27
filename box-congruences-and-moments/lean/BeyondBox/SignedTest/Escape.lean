module

public import BeyondBox.SignedTest.Step

/-!
# Finite propagation of a signed discrepancy to a proper conductor
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest


open MultiplierMoment

variable {N M K q n k : ℕ} {a σ : ℤ} {b C ε c L : ℝ}

/-- A finite version of the descent. The small average only concerns this
one set of nearby fractions. The selected proper conductor retains both
the uniform discrepancy threshold and enough room for the next step. -/
theorem proper_failure (hk : 2 < b/2*k)
    (hd : Scale N M K q a C (radius N b))
    (hp : Parameters b C ε c) (hs : Room N C (radius N b) ε c)
    (hm : MobAt N C (radius N b)) (hσ : σ = 1 ∨ σ = -1)
    (hε : ε < L/10) (hL : L ≤ 1) (hsmall : 1/radius N b ≤ L/16)
    (hbad : L ≤ (σ:ℝ)*E q a M N K) (hbudget : (q:ℝ) ≤ K*radius N b^(n+1))
    (hne : (testSet (radius N b) c N K q a σ).Nonempty)
    (hmean : (σ:ℝ)*(∑ p ∈ testSet (radius N b) c N K q a σ,
      primitiveValue ε M N K q a σ p) ≤
      L/8*(testSet (radius N b) c N K q a σ).card) :
    ∃ p ∈ testSet (radius N b) c N K q a σ, ∃ f ∈ (den p).divisors, f ≠ den p ∧
      L/4/(2:ℝ)^k < |E f (num q a σ p) M N (target σ ε K q (den p))| ∧
      Scale N M (target σ ε K q (den p)) f (num q a σ p) C (radius N b) ∧
      (f:ℝ) ≤ target σ ε K q (den p)*radius N b^n := by
  have hL' : 0 < L := by linarith [hp.epos]
  let G := testSet (radius N b) c N K q a σ
  have hlow : ∃ p ∈ G, (σ:ℝ)*primitiveValue ε M N K q a σ p ≤ L/8 := by
    by_contra! h
    have hh := sum_lt_sum_of_nonempty hne h
    rw [sum_const,nsmul_eq_mul,← mul_sum,mul_comm _ (L/8)] at hh
    exact hh.not_ge hmean
  obtain ⟨p,h,hlo⟩ := hlow
  obtain ⟨hdv,hmo⟩ := hd.compare hk hp hs hm hσ h
  have hper := hd.persistence hp hs hσ hε hL hbad h
  have hQ : 0 < den p := by
    have hh : 0 ≤ outer N (radius N b) := by unfold outer; positivity
    exact Nat.cast_pos.mp (hh.trans_lt (den_range hh (mem_family.mp h).1).1)
  have hdiv : ∃ f ∈ (den p).divisors, f ≠ den p ∧
      L/4/(2:ℝ)^k < |E f (num q a σ p) M N (target σ ε K q (den p))| := by
    by_contra! hc
    have hm' := mob_lower hQ hσ (show 0 ≤ L/4/(2:ℝ)^k by positivity) hdv hc hmo hper
    rw [mul_div_cancel₀ _ (show (2:ℝ)^k ≠ 0 by positivity)] at hm'
    unfold primitiveValue at hlo
    linarith only [hL',hsmall,hm',hlo]
  obtain ⟨f,hf,hf',he⟩ := hdiv
  exact ⟨p,h,f,hf,hf',he,hd.descend hp hs hσ h hbudget hf hf'⟩

end BeyondBox.SignedTest
