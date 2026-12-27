module

public import BeyondBox.Jacobian.Hypersurface

/-!
# Polynomial paths preserving the diagonal equations
-/

@[expose] public section

noncomputable section

open Finset Polynomial Matrix
open scoped Classical

namespace BeyondBox.MomentGeometry

variable {t : ℕ} {ι : Type} {L : Type} [Field L]

/-- A nonconstant polynomial path starting at a specified point, all of
whose prescribed power sums are constant polynomials. -/
def Motion (k : Fin t → ℕ) (a : ℕ) (I : Finset ι) (x : ι → L) : Prop :=
  ∃ f : ι → L[X], (∀ i ∈ I, (f i).natDegree ≤ a) ∧ (∀ i ∈ I, (f i).eval 0 = x i) ∧
    (∀ j, ∑ i ∈ I, (f i) ^ k j = C (∑ i ∈ I, x i ^ k j)) ∧
    ∃ i ∈ I, (f i).natDegree ≠ 0

variable {k : Fin t → ℕ} {a b : ℕ} {I : Finset ι} {x : ι → L}

theorem Motion.mono (h : Motion k a I x) (hab : a ≤ b) : Motion k b I x := by
  obtain ⟨f,hf,he,hs,hi⟩ := h
  exact ⟨f,fun i hi => (hf i hi).trans hab,he,hs,hi⟩

theorem Motion.pad [DecidableEq ι] (h : Motion k a I x) {r : ι} (hr : r ∉ I) (z : L) :
    Motion k a (insert r I) (Function.update x r z) := by
  obtain ⟨f,hf,he,hs,i,hi,hm⟩ := h
  have ne (s) (h : s ∈ I) : s ≠ r := fun e => hr (e ▸ h)
  refine ⟨Function.update f r (C z),?_,?_,?_,i,mem_insert_of_mem hi,?_⟩
  · intro s h
    rcases mem_insert.mp h with rfl|h
    · simp
    rw [Function.update_of_ne (ne s h)]
    exact hf _ h
  · intro s h
    rcases mem_insert.mp h with rfl|h
    · simp
    rw [Function.update_of_ne (ne s h),Function.update_of_ne (ne s h)]
    exact he _ h
  · intro j
    rw [sum_insert hr,sum_insert hr,Function.update_self,Function.update_self,
      map_add,map_pow]
    congr 1
    refine (sum_congr rfl (fun s h => ?_)).trans ((hs j).trans (congrArg C
      (sum_congr rfl fun s h => ?_)))
    · rw [Function.update_of_ne (ne s h)]
    · rw [Function.update_of_ne (ne s h)]
  · rwa [Function.update_of_ne (ne i hi)]

/-- Reindexing a motion on a restricted tuple into the ambient indices. -/
theorem Motion.lift (h : Motion k a univ (fun i : I => x i)) :
    Motion k a I x := by
  obtain ⟨f,hf,he,hs,i,_,hi⟩ := h
  let g (j : ι) := if h : j ∈ I then f ⟨j,h⟩ else 0
  have hg (j : I) : g j = f j := by simp [g,j.property]
  refine ⟨g,?_,?_,?_,i,i.property,by rwa [hg]⟩
  · intro j hj
    rw [show g j = f ⟨j,hj⟩ from hg ⟨j,hj⟩]
    exact hf _ (mem_univ _)
  · intro j hj
    rw [show g j = f ⟨j,hj⟩ from hg ⟨j,hj⟩]
    exact he _ (mem_univ _)
  · intro j
    rw [sum_subtype I (fun _ => Iff.rfl),sum_subtype I (fun _ => Iff.rfl)]
    simpa only [hg] using hs j

end BeyondBox.MomentGeometry
