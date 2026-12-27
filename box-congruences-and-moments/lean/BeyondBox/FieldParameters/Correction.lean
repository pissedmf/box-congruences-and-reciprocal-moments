module

public import BeyondBox.FieldParameters.Bridge

/-!
# Full discriminant recovery from finitely many selected primes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open BranchFactors

def partialQ (a b s : ℕ) : ℝ :=
  ∏ p ∈ s.primeFactors, (p : ℝ) ^ a.factorization p / (p : ℝ) ^ b.factorization p

theorem enlarged_product {a : ℕ} (ha : 0 < a) {s : Finset ℕ} (h : a.primeFactors ⊆ s) :
    (∏ p ∈ s, (p:ℝ) ^ a.factorization p) = (a:ℝ) := by
  have he : (∏ p ∈ a.primeFactors, (p : ℝ) ^ a.factorization p) = a := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization ha.ne').symm
  refine Eq.trans (prod_subset (f := fun p : ℕ ↦ (p:ℝ) ^ a.factorization p) h ?_).symm he
  intro p _ hp
  by_cases hprime : p.Prime
  · have hn : ¬ p ∣ a := fun hd ↦ hp (Nat.mem_primeFactors.mpr ⟨hprime, hd, ha.ne'⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hn, pow_zero]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hprime, pow_zero]

theorem partialQ_exact {a b s : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (h : ∀ p : ℕ, p.Prime → ¬p ∣ s → a.factorization p = b.factorization p) :
    partialQ a b s = (a : ℝ) / b := by
  let U := s.primeFactors ∪ (a.primeFactors ∪ b.primeFactors)
  have hu : s.primeFactors ⊆ U := subset_union_left
  have h₁ : a.primeFactors ⊆ U := subset_union_left.trans subset_union_right
  have h₂ : b.primeFactors ⊆ U := subset_union_right.trans subset_union_right
  unfold partialQ
  refine Eq.trans (prod_subset (f := fun p : ℕ ↦ (p : ℝ) ^ a.factorization p /
    (p : ℝ) ^ b.factorization p) hu ?_) ?_
  · intro p hp hn
    have hprime : p.Prime := by
      obtain h' | h' := mem_union.mp hp
      · exact (hn h').elim
      obtain h'' | h'' := mem_union.mp h' <;> exact Nat.prime_of_mem_primeFactors h''
    have hd : ¬p ∣ s := fun h' ↦ hn (Nat.mem_primeFactors.mpr ⟨hprime, h', hs.ne'⟩)
    have hp0 := hprime.pos
    rw [h p hprime hd, div_self (by positivity)]
  · rw [prod_div_distrib, enlarged_product ha h₁, enlarged_product hb h₂]

namespace Canonical
variable {τ ι : Type*} [Fintype ι] {R : Reduced τ} {m B : ℕ} {b : ℕ}
    (Z : Cover R ι m B)

/-- A geometric input to the signed tests. The finite product is a
positive rational, represented in the reals without rounding. -/
def Q (b : ℕ) (t : τ) (k : ℕ) : ℝ :=
  partialQ (Z.branch.delta (Z.f t)) (Z.disc t) (b * k)

theorem Q_exact (hb : 0 < b) (hz : Z.bad ∣ b) (t : τ) :
    Q Z b t (repeats (R.F t)) = Z.Q t := by
  unfold Q Cover.Q
  refine partialQ_exact (Z.branch.delta_pos (Z.pos t)) (Z.dpos t)
    (mul_pos hb (repeats_pos (R.nonzero t))) ?_
  intro p hp hn
  have hgood : ¬p ∣ Z.bad := fun h ↦ hn (dvd_mul_of_dvd_left (h.trans hz) _)
  have hk : ¬p ∣ repeats (R.F t) := fun h ↦ hn (dvd_mul_of_dvd_right h _)
  have he := Nat.factorization_eq_zero_of_not_dvd hk
  rw [repeats_factorization (R.nonzero t), Z.factors] at he
  obtain ⟨_, h₁, h₂⟩ := Z.branch.good_val (Z.pos t) (Z.tame t p hp hgood)
  rw [he, mul_zero, add_zero] at h₂
  exact le_antisymm h₂ h₁

theorem Q_pos (b : ℕ) (t : τ) (k : ℕ) : 0 < Q Z b t k := by
  unfold Q partialQ
  refine prod_pos fun p hp ↦ ?_
  have h := (Nat.prime_of_mem_primeFactors hp).pos
  positivity

end Canonical

end BeyondBox.FieldParameters
