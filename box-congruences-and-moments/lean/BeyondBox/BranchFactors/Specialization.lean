module

public import BeyondBox.BranchFactors.Cycles
public import BeyondBox.BranchFactors.Factors

/-!
# Separation and the tame orbit calculation imply the required local rule
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.BranchFactors

namespace BranchData

variable {ι : Type*} [Fintype ι] {m B d d' p : ℕ} {A : BranchData ι m B}
    {f g : ι → ℕ}

/-- Outside the bad primes the branch sections are separated, and the
tame different counts sheets less inertia orbits. On the local e-th
power map the k-th power of the generator is translation by k. -/
structure TameAction (A : BranchData ι m B) (f : ι → ℕ) (d p : ℕ) : Prop where
  separate : ∀ i j, (f i).factorization p ≠ 0 → (f j).factorization p ≠ 0 → i = j
  etale : (∀ i, (f i).factorization p = 0) → d = 0
  different : ∀ i, (f i).factorization p ≠ 0 →
    d = m - ∑ j, orbitCount ((A.cycle i).e j) ((f i).factorization p)

theorem TameAction.good (t : A.TameAction f d p) : A.Good f d p := by
  by_cases ht : ∀ i, (f i).factorization p = 0
  · exact Or.inl ⟨ht,t.etale ht⟩
  · obtain ⟨i,hi⟩ := not_forall.mp ht
    refine Or.inr ⟨i,fun j h => ?_,(t.different i hi).trans ((A.cycle i).orbit_index _)⟩
    by_contra h'
    exact h (t.separate j i h' hi)

theorem Good.determined (h : A.Good f d p) (h' : A.Good g d' p)
    (he : ∀ i, (f i).factorization p = (g i).factorization p) : d = d' := by
  rcases h with ⟨hn,rfl⟩|⟨i,hi,rfl⟩ <;>
    rcases h' with ⟨hn',rfl⟩|⟨j,hj,rfl⟩
  · rfl
  · rw [← he,hn,Pattern.powerIndex_zero]
  · rw [he,hn',Pattern.powerIndex_zero]
  · by_cases hij : i = j
    · subst j
      rw [he]
    · rw [he,hj i hij,← he j,hi j (Ne.symm hij),Pattern.powerIndex_zero,Pattern.powerIndex_zero]

end BranchData

end BeyondBox.BranchFactors
