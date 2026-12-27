module

public import BeyondBox.TwistEuler.Modulus

/-!
# Realizing a prescribed modulus and good prime labels
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistEuler

variable {n : ℕ} {S : Finset ℕ}

theorem exists_profile (S : Finset ℕ) {M : ℕ} (hM : M ≠ 0) (g : ℕ → Fin (n+1)) :
    ∃ q : P n S, m q = M ∧ ∀ p ∈ M.primeFactors, p ∉ S → (q.val p).i = g p := by
  let f (p : ℕ) : State n :=
    if p ∈ M.primeFactors then State.on (if p ∈ S then 0 else g p) (M.factorization p - 1)
    else 0
  have hf (p : ℕ) : p ∈ M.primeFactors ↔ f p ≠ 0 := by
    unfold f
    split
    · exact iff_of_true (by assumption) (by change State.on _ _ ≠ State.off; simp)
    · exact iff_of_false (by assumption) (not_not.mpr rfl)
  let v : ℕ →₀ State n := ⟨M.primeFactors,f,hf⟩
  have he (p : ℕ) (hp : p ∈ M.primeFactors) :
      v p = State.on (if p ∈ S then 0 else g p) (M.factorization p - 1) := ite_eq_left hp
  have hv (p : ℕ) (hp : p ∈ v.support) : Valid S p (v p) := by
    rw [he p hp]
    exact ⟨Nat.prime_of_mem_primeFactors hp, fun h => ite_eq_left h⟩
  let q : P n S := ⟨v,hv⟩
  refine ⟨q,?_,?_⟩
  · rw [m_eq]
    refine Eq.trans (prod_congr (show q.val.support = M.primeFactors from rfl) ?_)
      (Nat.prod_primeFactors_pow_factorization hM).symm
    intro p hp
    change p ^ (v p).h = _
    rw [he p hp, State.h_on, Nat.sub_add_cancel]
    exact Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hM
      (Nat.dvd_of_mem_primeFactors hp)
  · intro p hp hs
    change (v p).i = _
    rw [he p hp, State.i_on, ite_eq_right hs]

theorem uniqueness_of_m_and_good_indices {q q' : P n S} (hm : m q = m q')
    (hg : ∀ p ∈ (m q).primeFactors, p ∉ S → (q.val p).i = (q'.val p).i) : q = q' := by
  apply Subtype.ext
  ext p
  refine State.ext ?_ (by rw [← m_factorization, ← m_factorization, hm])
  by_cases hp : p ∈ (m q).primeFactors
  · by_cases hs : p ∈ S
    · have hp' : p ∈ q'.val.support := by rw [support_eq, ← hm]; exact hp
      rw [← support_eq] at hp
      rw [(q.property p hp).2 hs, (q'.property p hp').2 hs]
    · exact hg p hp hs
  · have hp' : p ∉ q'.val.support := by rw [support_eq, ← hm]; exact hp
    rw [← support_eq] at hp
    rw [Finsupp.notMem_support_iff.mp hp, Finsupp.notMem_support_iff.mp hp']

end BeyondBox.TwistEuler
