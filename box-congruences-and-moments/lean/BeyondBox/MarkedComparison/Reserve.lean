module

public import BeyondBox.MarkedComparison.Encoding

/-!
# Distinguishing the primary search from the reserve search
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

variable {ι κ γ : Type*} [Fintype ι] {Ω : Finset (κ → ℕ)}

namespace Search

variable {S : Search κ} {L R : Finset ℕ}

def failed (S : Search κ) (L : Finset ℕ) (x : κ → ℕ) := ∀ l ∈ L, ¬S.pass x l

theorem failed_iff (S : Search κ) (L : Finset ℕ) (x : κ → ℕ) :
    ¬ S.failed L x ↔ ∃ l ∈ L, S.pass x l := by
  simp [failed]

theorem primary_search (h : S.lists = L ∪ R) (ho : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (x : κ → ℕ) : (∃ l ∈ L, first S.lists (S.pass x) l) ↔ ¬S.failed L x := by
  rw [failed_iff]
  constructor
  · exact fun ⟨l,hl,hf⟩ => ⟨l,hl,hf.2.1⟩
  · intro hl
    obtain ⟨l, h₁, h₂,h₃⟩ := first_exists hl
    refine ⟨l,h₁,by rw [h]; exact mem_union_left _ h₁,h₂,?_⟩
    intro j hj hlt
    rw [h] at hj
    rcases mem_union.mp hj with hj | hj
    · exact h₃ j hj hlt
    · exact (hlt.not_ge (ho l h₁ j hj).le).elim

theorem reserve_search (h : S.lists = L ∪ R) (ho : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (x : κ → ℕ) :
    (∃ r ∈ R, first S.lists (S.pass x) r) ↔ S.failed L x ∧ ¬ S.failed S.lists x := by
  constructor
  · rintro ⟨r,hr,hf⟩
    exact ⟨fun l hl => hf.2.2 l (by rw [h]; exact mem_union_left _ hl) (ho l hl r hr),
      fun he => he r hf.1 hf.2.1⟩
  · rintro ⟨hl,hp⟩
    obtain ⟨r,hr⟩ := first_exists ((S.failed_iff S.lists x).mp hp)
    have hu := hr.1
    rw [h] at hu
    exact ⟨r,(mem_union.mp hu).resolve_left (fun h' => hl r h' hr.2.1),hr⟩

variable (hk : Fintype.card (Option ι) = S.k)
  (C : ∀ u : ↥S.tags, Partition (S.labelsOf u hk) Ω γ)

theorem primary_row (h : S.lists = L ∪ R) (ho : ∀ l ∈ L, ∀ r ∈ R, l < r) (x : κ → ℕ) :
    ∑ b, (S.canonical L hk C).K x b = if S.failed L x then 0 else 1 := by
  rw [Atlas.row]
  simp only [canonical_success, primary_search h ho]
  by_cases he : S.failed L x <;> simp [he]

theorem reserve_row (h : S.lists = L ∪ R) (ho : ∀ l ∈ L, ∀ r ∈ R, l < r) (x : κ → ℕ) :
    ∑ b, (S.canonical R hk C).K x b = if S.failed L x ∧ ¬ S.failed S.lists x then 1 else 0 := by
  rw [Atlas.row]
  simp only [canonical_success, reserve_search h ho]

end Search

end BeyondBox.MarkedComparison
