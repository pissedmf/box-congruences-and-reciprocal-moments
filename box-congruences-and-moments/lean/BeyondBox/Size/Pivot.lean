module

public import BeyondBox.Size.Family

/-!
# Fixing a ramified base element costs at most one independent variation
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Size

variable {K : Type} [Field K] {r : ℕ}
  {D : Scale K} {A : Subfield K} {x z : K} {S : Set K} {T : D.Res}

theorem shear {M : Type*} [AddCommGroup M] [Module K M]
    {p : Fin (r+1) → M} (hp : LinearIndependent K p)
    (j : Fin (r+1)) (c : Fin (r+1) → K) :
    LinearIndependent K (fun i : Fin r => c (j.succAbove i) • p j + p (j.succAbove i)) := by
  rw [Fintype.linearIndependent_iff] at hp ⊢
  intro a ha i
  let b := ∑ k, a k * c (j.succAbove k)
  let g : Fin (r+1) → K := j.insertNth b a
  have he : ∑ k, g k • p k = 0 := by
    rw [Fin.sum_univ_succAbove _ j]
    simp only [g,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,b,sum_smul]
    simpa only [smul_add,smul_smul,sum_add_distrib] using ha
  simpa [g] using hp g he (j.succAbove i)

theorem correction {u v : K} (hu : u ∈ A) (hv : v ∈ A)
    (h : D.ring.valuation v ≤ D.ring.valuation u) :
    ∃ c : D.ring, (c:K) ∈ A ∧ (c:K)*u+v=0 := by
  obtain ⟨c,hc⟩ := (D.ring.valuation_le_iff _ _).mp h
  by_cases hz : u=0
  · subst u
    rw [mul_zero] at hc
    exact ⟨0,A.zero_mem,by rw [mul_zero,zero_add,hc]⟩
  have ha : (c:K) ∈ A := by
    rw [show (c:K)=v*u⁻¹ by rw [← hc,mul_inv_cancel_right₀ hz]]
    exact A.mul_mem hv (A.inv_mem hu)
  exact ⟨-c,A.neg_mem ha,by change -(c:K)*u+v=0;rw [neg_mul,hc,neg_add_cancel]⟩

theorem pivot (y : Fin (r+1) → K) (hy : ∀ i, y i ∈ A) (D : Scale K) :
    ∃ j, ∃ c : Fin (r+1) → D.ring, ∀ i, (c i:K) ∈ A ∧ (c i:K)*y j + y i=0 := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => D.ring.valuation (y i)) univ_nonempty
  choose c hc using fun i => correction (hy j) (hy i) (hj i (mem_univ _))
  exact ⟨j,c,hc⟩

end BeyondBox.Size
