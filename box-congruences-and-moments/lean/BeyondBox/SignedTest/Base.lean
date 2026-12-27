module

public import BeyondBox.SignedTest.Rect
public import BeyondBox.MultiplierMoment.Defs
public import BeyondBox.SparseSieve.LinearSieve

/-!
# Signed test data and the divisor comparison
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest


open SparseSieve MultiplierMoment Filter

/-- Before the coprimality and factorization requirements, with positive second coordinate. -/
def pairs (U L : ℝ) (q : ℕ) (a : ℤ) : Finset (ℤ × ℤ) :=
  (rect U 0 U L).filter (fun p => a*p.1 ≡ p.2 [ZMOD q])

def den (p : ℤ × ℤ) : ℕ := p.1.toNat

def num (q : ℕ) (a σ : ℤ) (p : ℤ × ℤ) : ℤ :=
  (a*p.1 + σ*p.2) / q

def size (U L : ℝ) (q : ℕ) : ℝ := L*(U/q)

/-- For signed tests use coefficient `-σ*a` here. The point `p` records
`(Q, -σ*n)`, so the second coordinate is positive for either sign. -/
def family (U L : ℝ) (q : ℕ) (a : ℤ) : Finset (ℤ × ℤ) :=
  (pairs U L q a).filter (fun p =>
    rough ((size U L q)^((1:ℝ)/4)) (den p) ∧ IsCoprime p.2 p.1)

variable {U L : ℝ} {q : ℕ} {a σ : ℤ} {p : ℤ × ℤ}

@[simp] theorem mem_pairs : p ∈ pairs U L q a ↔ U < (p.1:ℝ) ∧
    (p.1:ℝ) ≤ 2*U ∧ 0 < (p.2:ℝ) ∧ (p.2:ℝ) ≤ L ∧ a*p.1 ≡ p.2 [ZMOD q] := by
  simp [pairs,two_mul,and_assoc]

@[simp] theorem mem_family : p ∈ family U L q a ↔ p ∈ pairs U L q a ∧
    rough ((size U L q)^((1:ℝ)/4)) (den p) ∧ IsCoprime p.2 p.1 := mem_filter

theorem den_eq (hU : 0 ≤ U) (h : p ∈ pairs U L q a) : (den p : ℤ) = p.1 :=
  Int.toNat_of_nonneg (by exact_mod_cast hU.trans (mem_pairs.mp h).1.le)

theorem den_range (hU : 0 ≤ U) (h : p ∈ pairs U L q a) :
    U < (den p : ℝ) ∧ (den p : ℝ) ≤ 2*U := by
  rw [← Int.cast_natCast,den_eq hU h]
  exact ⟨(mem_pairs.mp h).1,(mem_pairs.mp h).2.1⟩

theorem distinct_den (hU : 0 ≤ U) (hL : L < q) :
    Set.InjOn den (pairs U L q a : Set (ℤ × ℤ)) := by
  intro x hx y hy hden
  have he : x.1 = y.1 := by rw [← den_eq hU hx,← den_eq hU hy,hden]
  obtain ⟨_,_,hx₁,hx₂,hx₃⟩ := mem_pairs.mp hx
  obtain ⟨_,_,hy₁,hy₂,hy₃⟩ := mem_pairs.mp hy
  rw [he] at hx₃
  have h := hx₃.symm.trans hy₃
  unfold Int.ModEq at h
  rw [Int.emod_eq_of_lt (by exact_mod_cast hx₁.le) (by exact_mod_cast hx₂.trans_lt hL),
    Int.emod_eq_of_lt (by exact_mod_cast hy₁.le) (by exact_mod_cast hy₂.trans_lt hL)] at h
  exact Prod.ext he h

theorem lift_identity (hσ : σ = 1 ∨ σ = -1)
    (h : p ∈ pairs U L q (-σ*a)) :
    (q:ℤ)*num q a σ p = p.1*a + σ*p.2 := by
  have hd := (mem_pairs.mp h).2.2.2.2.dvd
  have h' := dvd_mul_of_dvd_right hd σ
  have he : σ * (p.2 - -σ*a*p.1) = a*p.1 + σ*p.2 := by
    rcases hσ with rfl|rfl <;> ring
  rw [he] at h'
  unfold num
  rw [Int.mul_ediv_cancel_of_dvd h',mul_comm p.1 a]

theorem coprime_iff (hσ : σ = 1 ∨ σ = -1)
    (h : p ∈ pairs U L q (-σ*a)) :
    IsCoprime p.2 p.1 ↔ IsCoprime (q:ℤ) p.1 ∧ IsCoprime (num q a σ p) p.1 := by
  rw [← IsCoprime.mul_left_iff,lift_identity hσ h,IsCoprime.mul_add_left_left_iff]
  rcases hσ with rfl|rfl
  · rw [one_mul]
  · rw [neg_one_mul,IsCoprime.neg_left_iff]

/-- For the tests we write `r = N^(b/2)`. -/
def radius (N : ℕ) (b : ℝ) : ℝ := (N:ℝ)^(b/2)
def outer (N : ℕ) (r : ℝ) : ℝ := (N:ℝ)^2/r^2
def width (K : ℕ) (r c : ℝ) : ℝ := c*K/r^2

structure Parameters (b C ε c : ℝ) : Prop where
  bpos : 0 < b
  bsmall : b < 1/20
  aspect : 1 ≤ C
  epos : 0 < ε
  esmall : ε < 1/10
  cpos : 0 < c
  csmall : c < ε/(2*C)

structure Scale (N M K q : ℕ) (a : ℤ) (C r : ℝ) : Prop where
  lo : (N:ℝ)/C ≤ M
  hi : (M:ℝ) ≤ C*N
  modulus : (q:ℝ)*r^4 ≤ (N:ℝ)^2
  length : r^20 ≤ K
  qpos : 0 < q
  cop : IsCoprime a (q:ℤ)

def Hard (N K q : ℕ) (r : ℝ) : Prop := (K:ℝ)*N < q*r

/-- Truelsen's uniform initial-interval conjecture, with the multiplier
written on the product side of the congruence. -/
def Truelsen : Prop :=
  ∀ (C δ η e : ℝ), 1 ≤ C → 0 < δ → 0 < η → 0 < e → ∀ᶠ N : ℕ in atTop,
    ∀ (M K q : ℕ) (a : ℤ), (N:ℝ)/C ≤ M → (M:ℝ) ≤ C*N →
      (q:ℝ) ≤ (N:ℝ)^(2-δ) → (N:ℝ)^η ≤ K → 0 < q → IsCoprime a (q:ℤ) →
      |E q a M N K| ≤ e

end BeyondBox.SignedTest

namespace BeyondBox.SignedTest


open MultiplierMoment SparseSieve ArithmeticFunction

theorem rough_dvd {X : ℝ} {m n : ℕ} (h : rough X n) (hn : n ≠ 0) (hd : m ∣ n) :
    rough X m := by
  intro p hp
  obtain ⟨hpr,hpm,_⟩ := Nat.mem_primeFactors.mp hp
  exact h p (Nat.mem_primeFactors.mpr ⟨hpr,hpm.trans hd,hn⟩)

theorem proper_quotient {X : ℝ} {f Q : ℕ} (hr : rough X Q)
    (hf : f ∈ Q.divisors) (hne : f ≠ Q) : (f:ℝ)*X ≤ Q := by
  obtain ⟨hd,hQ⟩ := Nat.mem_divisors.mp hf
  obtain ⟨m,hm⟩ := hd
  have h1 : m ≠ 1 := by intro he; apply hne; simpa [he] using hm.symm
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd h1
  have h0 : m ≠ 0 := by intro he; apply hQ; simp [hm,he]
  have he : p ∣ Q := by rw [hm]; exact hpm.trans (dvd_mul_left m f)
  have hp' := hr p (Nat.mem_primeFactors.mpr ⟨hp,he,hQ⟩)
  rw [hm,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left
    (hp'.trans (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hpm))) (by positivity)

private theorem double_prime {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    (p*m).divisors.card ≤ 2*m.divisors.card := by
  have hsub : (p*m).divisors ⊆ m.divisors ∪ m.divisors.image (p*·) := by
    intro d hd
    have hdp := (Nat.mem_divisors.mp hd).1
    by_cases h : p ∣ d
    · obtain ⟨r,rfl⟩ := h
      refine mem_union_right _ (mem_image.mpr ⟨r,Nat.mem_divisors.mpr ⟨?_,hm⟩,rfl⟩)
      obtain ⟨k,hk⟩ := hdp
      exact ⟨k,mul_left_cancel₀ hp.ne_zero (hk.trans (mul_assoc _ _ _))⟩
    · have hc := (hp.coprime_iff_not_dvd.mpr h).symm
      exact mem_union_left _ (Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_left hdp,hm⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add_left card_image_le _).trans_eq (two_mul _).symm))

/-- A fixed bound once the roughness threshold is a fixed positive power. -/
theorem divisor_count {X : ℝ} (hX : 0 < X) {n k : ℕ}
    (hn : n ≠ 0) (hr : rough X n) (hk : (n:ℝ) < X^k) :
    n.divisors.card ≤ 2^k := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hk
    have hp : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact (not_lt_of_ge hp hk).elim
  | succ k ih =>
    by_cases h : n = 1
    · rw [h]; simpa using (show 1 ≤ (2:ℕ)^(k+1) from one_le_pow₀ (by decide))
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    have hXp := hr p (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩)
    obtain ⟨m,rfl⟩ := hd
    have hm : m ≠ 0 := right_ne_zero_of_mul hn
    have hr' := rough_dvd hr hn (dvd_mul_left m p)
    have hk' : (m:ℝ) < X^k := by
      rw [pow_succ',Nat.cast_mul] at hk
      exact lt_of_mul_lt_mul_left ((mul_le_mul_of_nonneg_right hXp (Nat.cast_nonneg m)).trans_lt hk)
        hX.le
    rw [pow_succ']
    exact (double_prime hp hm).trans (Nat.mul_le_mul_left _ (ih hm hr' hk'))

/-- The Möbius-weighted discrepancy at the divisors of the lift. -/
def contribution (Q : ℕ) (A : ℤ) (M N R f : ℕ) : ℝ :=
  (moebius (Q / f) : ℝ) * E f A M N R

theorem contribution_bound {Q M N R : ℕ} {A : ℤ} {S : Finset ℕ} {B δ : ℝ}
    (hδ : 0 ≤ δ) (hc : (S.card:ℝ) ≤ B) (he : ∀ f ∈ S, |E f A M N R| ≤ δ) :
    |∑ f ∈ S, contribution Q A M N R f| ≤ B*δ := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _f ∈ S, δ := by
      apply sum_le_sum
      intro f hf
      rw [contribution,abs_mul]
      have hm : |(moebius (Q/f):ℝ)| ≤ 1 := by
        exact_mod_cast abs_moebius_le_one (n := Q/f)
      exact (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans (by simpa using he f hf)
    _ = S.card*δ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hδ

theorem mob_upper {Q M N R : ℕ} {A : ℤ} {B δ η : ℝ}
    (hδ : 0 ≤ δ) (hc : (Q.divisors.card:ℝ) ≤ B)
    (he : ∀ f ∈ Q.divisors, |E f A M N R| ≤ δ)
    (h : |P Q A M N R - ∑ f ∈ Q.divisors, contribution Q A M N R f| ≤ η) :
    |P Q A M N R| ≤ η+B*δ := by
  have hh := contribution_bound (Q := Q) hδ hc he
  have ha := abs_add_le (P Q A M N R - ∑ f ∈ Q.divisors, contribution Q A M N R f)
    (∑ f ∈ Q.divisors, contribution Q A M N R f)
  rw [sub_add_cancel] at ha
  exact ha.trans (add_le_add h hh)

/-- The coefficient of the full modulus is exactly one. -/
theorem mob_lower {Q M N R : ℕ} {A σ : ℤ} {B δ η L : ℝ}
    (hQ : 0 < Q) (hσ : σ = 1 ∨ σ = -1)
    (hδ : 0 ≤ δ) (hc : (Q.divisors.card:ℝ) ≤ B)
    (he : ∀ f ∈ Q.divisors, f ≠ Q → |E f A M N R| ≤ δ)
    (h : |P Q A M N R - ∑ f ∈ Q.divisors, contribution Q A M N R f| ≤ η)
    (hl : L ≤ (σ:ℝ) * E Q A M N R) :
    L - η - B*δ ≤ (σ:ℝ) * P Q A M N R := by
  have hc' : ((Q.divisors.erase Q).card:ℝ) ≤ B :=
    (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans hc
  have he' (f) (hf : f ∈ Q.divisors.erase Q) : |E f A M N R| ≤ δ :=
    he f (mem_erase.mp hf).2 (mem_erase.mp hf).1
  have hh := contribution_bound (Q := Q) hδ hc' he'
  have hm : contribution Q A M N R Q = E Q A M N R := by
    simp [contribution,Nat.div_self hQ]
  rw [← add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_refl Q,hQ.ne'⟩),hm] at h
  rw [abs_le] at h hh
  rcases hσ with rfl|rfl <;> push_cast at hl ⊢ <;> linarith

end BeyondBox.SignedTest
