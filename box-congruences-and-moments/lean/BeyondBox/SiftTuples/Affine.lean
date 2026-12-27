module

public import BeyondBox.SiftTuples.Sieve

/-!
# Sifting a shifted prime value together with the forbidden band primes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

/-- The ordinary local sieve density. -/
def density (B : Finset ℕ) : ℝ := ∏ p ∈ B, (1 - 1 / (p : ℝ))

/-- The second residue is a root of the affine form modulo p. -/
def affineRoot (d : ℕ) (s : ℤ) (p : ℕ) : ZMod p :=
  (d : ZMod p)⁻¹ * (-(s : ZMod p))

theorem affineRoot_eq {d p : ℕ} (s : ℤ) (hd : d.Coprime p) :
    (d : ZMod p) * affineRoot d s p + s = 0 := by
  rw [affineRoot, ← mul_assoc, ZMod.coe_mul_inv_eq_one d hd, one_mul, neg_add_cancel]

theorem affineRoot_ne_zero {d p : ℕ} {s : ℤ} (hd : d.Coprime p) (hs : ¬ (p : ℤ) ∣ s) :
    affineRoot d s p ≠ 0 := by
  intro h
  have hx := affineRoot_eq s hd
  rw [h, mul_zero, zero_add] at hx
  exact hs ((ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp hx)

/-- Exclude zero on the forbidden band primes, and one affine residue on active primes. -/
def doubleClasses (B U : Finset ℕ) (d : ℕ) (s : ℤ) (p : ℕ) : Finset (ZMod p) :=
  (if p ∈ B then {0} else ∅) ∪ (if p ∈ U then {affineRoot d s p} else ∅)

theorem doubleClasses_card {B U : Finset ℕ} {d : ℕ} {s : ℤ}
    (hU : ∀ p ∈ U, d.Coprime p ∧ ¬ (p : ℤ) ∣ s) (p : ℕ) :
    ((doubleClasses B U d s p).card : ℝ) =
      (if p ∈ B then 1 else 0) + (if p ∈ U then 1 else 0) := by
  by_cases hu : p ∈ U
  · have h0 := (affineRoot_ne_zero (hU p hu).1 (hU p hu).2).symm
    by_cases hb : p ∈ B <;> norm_num [doubleClasses, hu, hb, h0]
  · by_cases hb : p ∈ B <;> simp [doubleClasses, hu, hb]

private theorem density_extend {B P : Finset ℕ} (hB : B ⊆ P) :
    (∏ p ∈ P, (1 - (if p ∈ B then 1 else 0) / (p : ℝ))) = density B := by
  unfold density
  rw [← prod_subset hB (f := fun p => 1 - (if p ∈ B then 1 else 0) / (p : ℝ))
    (fun p _ h => by simp [h])]
  exact prod_congr rfl fun p hp => by rw [ite_eq_left hp]

theorem doubleClasses_density {B U : Finset ℕ} {d : ℕ} {s : ℤ}
    (hU : ∀ p ∈ U, d.Coprime p ∧ ¬ (p : ℤ) ∣ s)
    (hP : ∀ p ∈ B ∪ U, Nat.Prime p) :
    (∏ p ∈ B ∪ U, (1 - (doubleClasses B U d s p).card / (p : ℝ))) ≤
      density B * density U := by
  rw [← density_extend (subset_union_left : B ⊆ B ∪ U),
      ← density_extend (subset_union_right : U ⊆ B ∪ U), ← prod_mul_distrib]
  refine prod_le_prod₀ ?_ ?_
  · intro p hp
    let : NeZero p := ⟨(hP p hp).ne_zero⟩
    have hx : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
    exact sub_nonneg.mpr ((div_le_one hx).mpr (by
      exact_mod_cast (card_le_univ (doubleClasses B U d s p)).trans_eq (ZMod.card p)))
  · intro p hp
    rw [doubleClasses_card hU, add_div]
    have hn : 0 ≤ (if p ∈ B then 1 else 0) / (p : ℝ) := by positivity
    have hm : 0 ≤ (if p ∈ U then 1 else 0) / (p : ℝ) := by positivity
    linarith [mul_nonneg hn hm]

theorem avoids_doubleClasses {B U : Finset ℕ} {d v : ℕ} {s : ℤ}
    (hU : ∀ p ∈ U, d.Coprime p ∧ ¬ (p : ℤ) ∣ s)
    (hB : ∀ p ∈ B, ¬p ∣ v) (hv : ∀ p ∈ U, ¬(p : ℤ) ∣ (d : ℤ) * v + s) :
    ∀ p ∈ B ∪ U, (v : ZMod p) ∉ doubleClasses B U d s p := by
  intro p _ hm
  unfold doubleClasses at hm
  rcases mem_union.mp hm with h | h
  · split at h
    · rename_i hp
      exact hB p hp ((ZMod.natCast_eq_zero_iff _ _).mp (mem_singleton.mp h))
    · exact notMem_empty _ h
  · split at h
    · rename_i hp
      apply hv p hp
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul,
        Int.cast_natCast, Int.cast_natCast, mem_singleton.mp h]
      exact affineRoot_eq s (hU p hp).1
    · exact notMem_empty _ h

/-- Simultaneous sieve. This includes the case that the largest variable is the
modulus by setting `B = ∅`, or the ordinary unweighted sieve by setting `U = ∅`. -/
theorem simultaneous {a b : ℕ} (hab : a ≤ b)
    {B U : Finset ℕ} {d : ℕ} {s : ℤ}
    (hP : ∀ p ∈ B ∪ U, Nat.Prime p)
    (hU : ∀ p ∈ U, d.Coprime p ∧ ¬ (p : ℤ) ∣ s)
    (A : Finset ℕ) (hA : A ⊆ Ico a b) (hB : ∀ v ∈ A, ∀ p ∈ B, ¬p ∣ v)
    (hv : ∀ v ∈ A, ∀ p ∈ U, ¬(p : ℤ) ∣ (d : ℤ) * v + s) (j : ℕ) :
    (A.card : ℝ) ≤ (b - (a : ℝ)) * (density B * density U) +
      brunError 2 (b - (a : ℝ)) (B ∪ U).card
        (∑ p ∈ B ∪ U, (doubleClasses B U d s p).card / (p : ℝ)) j := by
  have hc : ∀ p ∈ B ∪ U, ((doubleClasses B U d s p).card : ℝ) ≤ 2 := by
    intro p _
    rw [doubleClasses_card hU]
    split <;> split <;> norm_num
  have h := interval_brun hab (B ∪ U) (doubleClasses B U d s) hP (by norm_num) hc j
  have ht : A ⊆ (Ico a b).filter
      (fun v : ℕ => ∀ p ∈ B ∪ U, (v : ZMod p) ∉ doubleClasses B U d s p) :=
    fun v h => mem_filter.mpr ⟨hA h, avoids_doubleClasses hU (hB v h) (hv v h)⟩
  refine (Nat.cast_le.mpr (card_le_card ht)).trans ?_
  have hM := mul_le_mul_of_nonneg_left (doubleClasses_density hU hP)
    (sub_nonneg.mpr (by exact_mod_cast hab : (a : ℝ) ≤ b))
  linarith [(abs_le.mp h).2]

end BeyondBox.SiftTuples
