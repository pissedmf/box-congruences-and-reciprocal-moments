module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Exact Möbius inversion on the square part of a quartic
-/

@[expose] public section

noncomputable section

open ArithmeticFunction Finset
open scoped Classical

namespace BeyondBox.TwistDirections

open scoped ArithmeticFunction

def mob (k : ℕ) : ℝ := (ArithmeticFunction.moebius k : ℤ)

theorem abs_mob_le (k : ℕ) : |mob k| ≤ 1 := by
  unfold mob
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))

theorem mob_divisors (n : ℕ) :
    ∑ k ∈ n.divisors, mob k = if n = 1 then 1 else 0 := by
  have h : ∑ k ∈ n.divisors, ArithmeticFunction.moebius k =
      if n = 1 then 1 else (0:ℤ) := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  unfold mob
  exact_mod_cast h

theorem square_divisibility {d m u : ℕ} (hd : Squarefree d) (hm : 0 < m) (hu : 0 < u) :
    u^2 ∣ d*m^2 ↔ u ∣ m := by
  refine ⟨fun h => ?_, fun h => dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h _) _⟩
  rw [← Nat.factorization_le_iff_dvd hu.ne' hm.ne']
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hu.ne')
    (mul_ne_zero hd.ne_zero (pow_ne_zero _ hm.ne')), Nat.factorization_mul hd.ne_zero
      (pow_ne_zero _ hm.ne'), Nat.factorization_pow, Nat.factorization_pow] at h
  intro p
  have hp := h p
  simp only [smul_apply, add_apply, smul_eq_mul] at hp
  have hd' := hd.natFactorization_le_one p
  omega

theorem mob_sift {m s B : ℕ} (hm : 0 < m) (hs : 0 < s) (hB : s ≤ B) :
    (∑ k ∈ Icc 1 B, if m*k ∣ s then mob k else 0) = if s = m then 1 else 0 := by
  by_cases h : m ∣ s
  · obtain ⟨u,rfl⟩ := h
    have hu : 0 < u := Nat.pos_of_mul_pos_left hs
    have huB := (Nat.le_mul_of_pos_left u hm).trans hB
    have he : (Icc 1 B).filter (fun k => m*k ∣ m*u) = u.divisors := by
      ext k
      rw [mem_filter, mem_Icc, Nat.mul_dvd_mul_iff_left hm, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,hu.ne'⟩, fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 hu, (Nat.le_of_dvd hu h.1).trans huB⟩, h.1⟩⟩
    rw [← sum_filter, he, mob_divisors]
    simp [Nat.mul_eq_left hm.ne']
  · have hne : s ≠ m := fun e => h (e ▸ dvd_refl _)
    have hz : ∀ k, ¬ m*k ∣ s := fun k h' => h (dvd_trans (dvd_mul_right _ _) h')
    simp [hne,hz]

variable {V : Type*}

/-- One finite real-region census, restricted to primitive vectors
whose root modulo the prescribed square lies in the chosen profile. -/
structure Row (V : Type*) (m : ℕ) where
  vectors : Finset V
  q : V → ℕ
  free : V → ℕ
  sq : V → ℕ
  hpos : 0 < m
  pos : ∀ v ∈ vectors, 0 < sq v
  sf : ∀ v ∈ vectors, Squarefree (free v)
  split : ∀ v ∈ vectors, q v = free v * sq v ^ 2
  bound : ℕ
  large : ∀ v ∈ vectors, sq v ≤ bound

namespace Row

variable {m : ℕ}

def exactCount (R : Row V m) : ℝ := (R.vectors.filter fun v => R.sq v = m).card

def latticeCount (R : Row V m) (k : ℕ) : ℝ :=
  (R.vectors.filter fun v => (m*k)^2 ∣ R.q v).card

theorem exact_sieve (R : Row V m) :
    R.exactCount = ∑ k ∈ Icc 1 R.bound, mob k * R.latticeCount k := by
  have hc (k : ℕ) : mob k * R.latticeCount k =
      ∑ v ∈ R.vectors, if (m*k)^2 ∣ R.q v then mob k else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  simp_rw [hc]
  rw [sum_comm]
  have he (v) (hv : v ∈ R.vectors) :
      (∑ k ∈ Icc 1 R.bound, if (m*k)^2 ∣ R.q v then mob k else 0) =
        if R.sq v = m then (1:ℝ) else 0 := by
    rw [← mob_sift R.hpos (R.pos v hv) (R.large v hv)]
    apply sum_congr rfl
    intro k hk
    have hk' : 0 < k := (mem_Icc.mp hk).1
    simp only [R.split v hv, square_divisibility (R.sf v hv) (R.pos v hv) (mul_pos R.hpos hk')]
  rw [sum_congr rfl he, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

def tail (R : Row V m) (K : ℕ) := ∑ k ∈ Ioc K R.bound, R.latticeCount k

theorem truncation (R : Row V m) {K : ℕ} (hK : K ≤ R.bound) :
    |R.exactCount - ∑ k ∈ Icc 1 K, mob k * R.latticeCount k| ≤ R.tail K := by
  have he : Icc 1 R.bound = Icc 1 K ∪ Ioc K R.bound := by
    ext k
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 K) (Ioc K R.bound) := by
    rw [Finset.disjoint_left]
    exact fun _ h1 h2 => (mem_Ioc.mp h2).1.not_ge (mem_Icc.mp h1).2
  rw [R.exact_sieve, he, sum_union hd, add_sub_cancel_left]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro k _
  have hn : 0 ≤ R.latticeCount k := Nat.cast_nonneg _
  rw [abs_mul, abs_of_nonneg hn]
  exact mul_le_of_le_one_left hn (abs_mob_le k)

end Row

end BeyondBox.TwistDirections
