module

public import BeyondBox.SpecializationFields.Branch
public import BeyondBox.BranchFactors.Reduced

/-!
# Tame branch support and unramified contacts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SpecializationFields

open BeyondBox.BranchFactors Real

variable {m n : ℕ}

/-- The good support is obtained by removing the prescribed bad primes from
the prime factors of the absolute discriminant. -/
def ramified (bad : Finset ℕ) (D : ℕ) := D.primeFactors \ bad

theorem of_tame {bad : Finset ℕ} {D : ℕ} (hn : n ≠ 0) (hd : D ≠ 0)
    (ht : ∀ p : ℕ, p.Prime → p ∉ bad → Tame m (n.factorization p) (D.factorization p)) :
    BranchSupport bad (ramified bad D) n := by
  refine ⟨hn, ?_, ?_⟩
  · intro p hp
    obtain ⟨hm, hb⟩ := mem_sdiff.mp hp
    obtain ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp hm
    exact hpr.mem_primeFactors ((ht p hpr hb).support hpr hn
      ((hpr.dvd_iff_one_le_factorization hd).mp hpd)) hn
  · intro p hp hb hv
    have hpr := Nat.prime_of_mem_primeFactors hp
    exact mem_sdiff.mpr ⟨hpr.mem_primeFactors ((hpr.dvd_iff_one_le_factorization hd).mpr
      ((ht p hpr hb).ramifies hv)) hd, hb⟩

/-- The local loss estimate itself implies the required bound
for the number of cycles at an unramified contact. -/
theorem unramified_weight (c : Pattern m) {k : ℕ} (hk : 0 < k)
    (hu : c.powerIndex k = 0) :
    m ≤ (m - c.index) * k := by
  have hl := c.loss_le k
  rw [hu, zero_add, Nat.mul_sub, mul_one] at hl
  have hm := Nat.le_mul_of_pos_right m hk
  rw [Nat.sub_mul]
  omega

/-- The two constructions of the repeated part coincide. -/
theorem repeated_cast {τ : Type*} (A : Reduced τ) (t : τ) :
    (repeated (A.F t) : ℝ) = A.K t := by
  rw [repeated_eq_div (A.nonzero t).ne']
  rfl

/-- Logarithm of the product of a set of primes. -/
def mass (s : Finset ℕ) : ℝ := ∑ p ∈ s, log p

lemma log_nonneg_nat (p : ℕ) : 0 ≤ log (p : ℝ) := by
  rcases eq_or_ne p 0 with rfl|hp
  · simp
  exact log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hp))

theorem mass_le_log {s : Finset ℕ} (hs : s ⊆ n.primeFactors) (hn : 0 < n) :
    mass s ≤ log n := by
  have hp : ∀ p ∈ s, 0 < (p : ℝ) := fun _ hm => Nat.cast_pos.mpr
    (Nat.pos_of_mem_primeFactors (hs hm))
  have hd : (∏ p ∈ s, p) ∣ n :=
    (prod_dvd_prod_of_subset _ _ id hs).trans n.prod_primeFactors_dvd
  unfold mass
  rw [← log_prod fun p h => (hp p h).ne']
  apply log_le_log (prod_pos hp)
  rw [← Nat.cast_prod (fun p => p) s]
  exact Nat.cast_le.mpr (Nat.le_of_dvd hn hd)

lemma weighted_mass_le (s : Finset ℕ) (n : ℕ) :
    (∑ p ∈ s, (n.factorization p : ℝ) * log p) ≤ log n := by
  rw [log_nat_eq_sum_factorization, Finsupp.sum]
  have hsub : s ∩ n.factorization.support ⊆ n.factorization.support := inter_subset_right
  calc
    _ = ∑ p ∈ s ∩ n.factorization.support, (n.factorization p : ℝ) * log p := by
      symm
      apply sum_subset inter_subset_left
      intro p hp hx
      have hz : n.factorization p = 0 := by
        by_contra hn
        exact hx (mem_inter.mpr ⟨hp, Finsupp.mem_support_iff.mpr hn⟩)
      simp [hz]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (log_nonneg_nat p)

variable {ι τ : Type*} [Fintype ι] {B : ℕ}

/-- Arithmetic realization of the orbit data. Every good contact is
accounted for by a factor and its actual sheet inertia. -/
structure Contacts (A : Reduced τ) (D : τ → ℕ) (bad : Finset ℕ) (b : BranchData ι m B) where
  degree : A.r = b.r
  pos : 0 < m
  disc : ∀ t, D t ≠ 0
  tame : ∀ t p, Nat.Prime p → p ∉ bad →
    Tame m ((A.F t).factorization p) ((D t).factorization p)
  value : ι → τ → ℕ
  H : ι → ℝ
  growth : ∀ i t, log (value i t : ℝ) ≤ (b.degree i : ℝ) * log (A.h t) + H i
  orbit : ∀ t p, p ∈ (A.F t).primeFactors → p ∉ bad →
    ∃ i, 0 < (value i t).factorization p ∧
      (D t).factorization p = (b.cycle i).powerIndex ((value i t).factorization p)

namespace Contacts

variable {A : Reduced τ} {D : τ → ℕ} {bad : Finset ℕ} {b : BranchData ι m B}
    (Q : Contacts A D bad b)

def unitWeight (b : BranchData ι m B) (i : ι) : ℝ := 1 - ((b.cycle i).index : ℝ) / m

include Q

theorem supported (t : τ) : BranchSupport bad (ramified bad (D t)) (A.F t) :=
  of_tame (A.nonzero t).ne' (Q.disc t) (Q.tame t)

theorem ramified_mass (t : τ) :
    mass (ramified bad (D t)) ≤ A.r * log (A.h t) + log A.C := by
  refine (mass_le_log (Q.supported t).supported (A.nonzero t)).trans ?_
  refine (log_le_log (Nat.cast_pos.mpr (A.nonzero t)) (A.growth t)).trans ?_
  rw [log_mul A.C_pos.ne' (pow_ne_zero _ (A.h_pos t).ne'), log_pow, add_comm]

theorem weight_pos (i : ι) : 0 < unitWeight b i := by
  exact sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr Q.pos)).mpr
    (by exact_mod_cast (b.cycle i).index_lt))

theorem weighted_degree :
    (∑ i, unitWeight b i * b.degree i) = (A.r : ℝ) - B / (m : ℝ) := by
  rw [Q.degree, BranchData.r, Nat.cast_sum]
  have h : (∑ i, (b.degree i : ℝ) * (b.cycle i).index) = B := by
    exact_mod_cast b.riemannHurwitz
  rw [← h, div_eq_mul_inv, sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold unitWeight; ring

theorem unramified_charge (t : τ) (p : ℕ) (hp : p ∈ (A.F t).primeFactors)
    (hb : p ∉ bad) (hr : p ∉ ramified bad (D t)) :
    log p ≤ ∑ i, unitWeight b i * ((Q.value i t).factorization p * log p) := by
  obtain ⟨i, hk, hd⟩ := Q.orbit t p hp hb
  have hz : (D t).factorization p = 0 := by
    by_contra hn
    exact hr (mem_sdiff.mpr ⟨(Nat.prime_of_mem_primeFactors hp).mem_primeFactors
      (Nat.dvd_of_factorization_pos hn) (Q.disc t), hb⟩)
  have hh := unramified_weight (b.cycle i) hk (hd.symm.trans hz)
  have hu : (1 : ℝ) ≤ unitWeight b i * (Q.value i t).factorization p := by
    have hm : (0 : ℝ) < m := Nat.cast_pos.mpr Q.pos
    have hl : (m : ℝ) ≤ (m - ((b.cycle i).index : ℝ)) * (Q.value i t).factorization p := by
      rw [← Nat.cast_sub (b.cycle i).index_lt.le]
      exact_mod_cast hh
    unfold unitWeight
    field_simp
    linarith
  calc
    _ ≤ unitWeight b i * ((Q.value i t).factorization p * log p) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (log_nonneg_nat _) hu
    _ ≤ _ := single_le_sum (f := fun j =>
      unitWeight b j * ((Q.value j t).factorization p * log p))
      (fun j _ => mul_nonneg (Q.weight_pos j).le
        (mul_nonneg (Nat.cast_nonneg _) (log_nonneg_nat _))) (mem_univ _)

def overhead := ∑ i, unitWeight b i * Q.H i

theorem unramified_mass (t : τ) :
    mass (((A.F t).primeFactors \ bad) \ ramified bad (D t)) ≤
      ((A.r : ℝ) - B / (m : ℝ)) * log (A.h t) + Q.overhead := by
  let s := ((A.F t).primeFactors \ bad) \ ramified bad (D t)
  calc
    _ ≤ ∑ p ∈ s, ∑ i, unitWeight b i * ((Q.value i t).factorization p * log p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp', hr⟩ := mem_sdiff.mp hp
      exact Q.unramified_charge t p (mem_sdiff.mp hp').1 (mem_sdiff.mp hp').2 hr
    _ ≤ ∑ i, unitWeight b i * ((b.degree i : ℝ) * log (A.h t) + Q.H i) := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((weighted_mass_le s _).trans (Q.growth i t))
        (Q.weight_pos i).le
    _ = _ := by
      simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, Q.weighted_degree, overhead]

end Contacts

end BeyondBox.SpecializationFields
