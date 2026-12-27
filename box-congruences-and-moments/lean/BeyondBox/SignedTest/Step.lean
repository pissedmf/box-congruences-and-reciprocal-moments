module

public import BeyondBox.SignedTest.Geometry

/-!
# The proper-conductor descent and the amount of primitive error
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest


open MultiplierMoment SparseSieve Filter

def testSet (r c : ℝ) (N K q : ℕ) (a σ : ℤ) : Finset (ℤ × ℤ) :=
  family (outer N r) (width K r c) q (-σ*a)

def primitiveValue (ε : ℝ) (M N K q : ℕ) (a σ : ℤ) (p : ℤ × ℤ) : ℝ :=
  P (den p) (num q a σ p) M N (target σ ε K q (den p))

variable {N M K q Q f n : ℕ} {a σ : ℤ} {b C r ε c L : ℝ}
    {p : ℤ × ℤ}

theorem Scale.modulus' (hd : Scale N M K q a C r)
    (hr : 1 ≤ r) : (q:ℝ)*r ≤ (N:ℝ)^2 := by
  have hp : r ≤ r^4 := by simpa using pow_le_pow_right₀ hr (show 1 ≤ 4 by norm_num)
  exact (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg q)).trans hd.modulus

theorem below_product (hC : 0 < C) (hr : C ≤ r) (hM : (N:ℝ)/C ≤ M)
    (hq : (q:ℝ)*r ≤ (N:ℝ)^2) : q ≤ M*N := by
  rw [div_le_iff₀ hC] at hM
  have h₁ := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg q)
  have h₂ := mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg N)
  have hh : (q:ℝ) ≤ (M:ℝ)*N :=
    le_of_mul_le_mul_right (by linarith) hC
  exact_mod_cast hh

theorem test_coprime (hp : p ∈ testSet r c N K q a σ) (hσ : σ = 1 ∨ σ = -1) :
    IsCoprime (num q a σ p) (den p : ℤ) := by
  obtain ⟨h,_,hc⟩ := mem_family.mp hp
  rw [den_eq (by unfold outer; positivity) h]
  exact ((coprime_iff hσ h).mp hc).2

theorem Scale.persistence (hd : Scale N M K q a C r)
    (hp : Parameters b C ε c) (hs : Room N C r ε c)
    (hσ : σ = 1 ∨ σ = -1) (hgap : ε < L/10) (hl : L ≤ 1)
    (hbad : L ≤ (σ:ℝ) * E q a M N K) (h : p ∈ testSet r c N K q a σ) :
    L/2 ≤ (σ:ℝ) * E (den p) (num q a σ p) M N (target σ ε K q (den p)) := by
  have hr : 0 < r := by linarith [hs.radius]
  have hN : 0 < N := Nat.cast_pos.mp (hr.trans_le hs.size)
  have hC : 0 < C := by linarith [hp.aspect]
  have h' := (mem_family.mp h).1
  have h₀ : 0 ≤ outer N r := by unfold outer; positivity
  have hQ := (den_range h₀ h').1
  have hm : 0 ≤ p.2 := by exact_mod_cast (mem_pairs.mp h').2.2.1.le
  refine persist hσ hp.epos hgap hl hd.qpos (Nat.cast_pos.mp (h₀.trans_lt hQ))
    (hd.Mpos hN hC) hN (hd.Kpos hr) hm ?_ (hd.shift hp hs h') (hd.rounding hp hs hQ) hbad
  rw [den_eq h₀ h']
  exact lift_identity hσ h'

/-- Losing a proper divisor preserves the scale and saves at least one
power of `r` in the ratio of modulus to target. -/
theorem Scale.descend (hd : Scale N M K q a C r)
    (hp : Parameters b C ε c) (hs : Room N C r ε c)
    (hσ : σ = 1 ∨ σ = -1) (h : p ∈ testSet r c N K q a σ)
    (hbudget : (q:ℝ) ≤ K*r^(n+1)) (hf : f ∈ (den p).divisors) (hne : f ≠ den p) :
    Scale N M (target σ ε K q (den p)) f (num q a σ p) C r ∧
      (f:ℝ) ≤ target σ ε K q (den p) * r^n := by
  have hr : 0 < r := by linarith [hs.radius]
  have hq : (0:ℝ) < q := by exact_mod_cast hd.qpos
  have hK : (0:ℝ) < K := by exact_mod_cast hd.Kpos hr
  have h₀ : 0 ≤ outer N r := by unfold outer; positivity
  obtain ⟨hQ,hQ'⟩ := den_range h₀ (mem_family.mp h).1
  have hrough := hd.rough hp hs h
  have hf' := proper_quotient hrough hf hne
  let R := target σ ε K q (den p)
  have hR : K ≤ R := hd.target_grows hp hs hσ hQ
  refine ⟨⟨hd.lo,hd.hi,?_,hd.length.trans (Nat.cast_le.mpr hR),?_,?_⟩,?_⟩
  · have hh := lift_modulus hs hQ'
    have hr' : 1 ≤ r := by linarith [hs.radius]
    exact hf'.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) hr').trans hh)
  · exact Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hf).1 (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hf).2)
  · exact (test_coprime h hσ).of_isCoprime_of_dvd_right
      (by exact_mod_cast (Nat.mem_divisors.mp hf).1)
  have hRT : (K:ℝ)*den p/q/2 ≤ R := (hd.target_lower hp hs hσ hQ).2
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),div_le_iff₀ hq] at hRT
  have hrf : 2*r ≤ r^4 := by
    have h₁ : 1 ≤ r := by linarith [hs.radius]
    have h₂ := pow_le_pow_right₀ h₁ (show 2 ≤ 4 by norm_num)
    nlinarith [hs.radius]
  have hfr := (mul_le_mul_of_nonneg_left hrf (Nat.cast_nonneg f)).trans hf'
  have h₁ := mul_le_mul_of_nonneg_left hfr hK.le
  have h₂ := mul_le_mul_of_nonneg_left hbudget (show 0 ≤ (R:ℝ)*2 by positivity)
  rw [pow_succ] at h₂
  change (f:ℝ) ≤ R * r^n
  apply le_of_mul_le_mul_right _ (show 0 < (K:ℝ)*r by positivity)
  linarith only [h₁,hRT,h₂]

/-- Real-power comparison independent of the integer input. -/
theorem scale_power {N k : ℕ} {b : ℝ} :
    radius N b ^ k = (N:ℝ)^(b/2*k) := by
  rw [Real.rpow_mul (by positivity),Real.rpow_natCast]
  rfl

def MobAt (N : ℕ) (C r : ℝ) : Prop :=
  ∀ (M K q : ℕ) (a : ℤ), (N:ℝ)/C ≤ M → (M:ℝ) ≤ C*N →
    0 < K → 0 < q → q ≤ M*N → IsCoprime a (q:ℤ) →
    ∀ z : ℝ, 1 < z → SparseSieve.rough z q → 1 < q →
    |P q a M N K - ∑ f ∈ q.divisors, contribution q a M N K f| ≤ r/z

/-- The divisor count is bounded by a constant depending only on `b`. -/
theorem Scale.compare {k : ℕ} (hk : 2 < b/2*k)
    (hd : Scale N M K q a C (radius N b)) (hp : Parameters b C ε c)
    (hs : Room N C (radius N b) ε c) (hm : MobAt N C (radius N b))
    (hσ : σ = 1 ∨ σ = -1) (h : p ∈ testSet (radius N b) c N K q a σ) :
    (((den p).divisors.card : ℝ) ≤ 2^k) ∧
      |primitiveValue ε M N K q a σ p -
        ∑ f ∈ (den p).divisors, contribution (den p) (num q a σ p)
          M N (target σ ε K q (den p)) f| ≤ 1 / radius N b := by
  let r := radius N b
  have hr : 1 < r := by unfold r; linarith [hs.radius]
  have hC : 0 < C := by linarith [hp.aspect]
  have hr' : 0 < r := by linarith
  have hN : 1 < (N:ℝ) := hr.trans_le hs.size
  have h₀ : 0 ≤ outer N r := by unfold outer; positivity
  obtain ⟨hQ,hQ'⟩ := den_range h₀ (mem_family.mp h).1
  have hlu := lift_large hs hQ
  have hQpos : 0 < den p := by omega
  have hsm := lift_modulus hs hQ'
  have hr₄ : r ≤ r^4 := by simpa using pow_le_pow_right₀ hr.le (show 1 ≤ 4 by norm_num)
  have hrough := hd.rough hp hs h
  constructor
  · have hQk : (den p : ℝ) < (radius N b)^k := by
      rw [scale_power]
      have h₁ := (le_mul_of_one_le_right (Nat.cast_nonneg (den p)) hr.le).trans hsm
      have h₂ := Real.rpow_lt_rpow_of_exponent_lt hN hk
      rw [Real.rpow_two] at h₂
      exact h₁.trans_lt h₂
    exact_mod_cast divisor_count hr' hQpos.ne' (fun l hl => hr₄.trans (hrough l hl)) hQk
  · have hR := lt_of_lt_of_le (hd.Kpos hr') (hd.target_grows hp hs hσ hQ)
    have hc := hm _ _ _ _ hd.lo hd.hi hR hQpos
      (below_product hC hs.aspect hd.lo hsm) (test_coprime h hσ)
      (r^4) (hr.trans_le hr₄) hrough hlu
    apply hc.trans
    change r / r^4 ≤ 1 / r
    rw [div_le_div_iff₀ (by positivity) hr',one_mul,← sq]
    exact pow_le_pow_right₀ hr.le (by norm_num)

end BeyondBox.SignedTest
