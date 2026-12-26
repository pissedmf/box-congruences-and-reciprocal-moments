module

public import BeyondBox.Size.Residue

/-!
# Rank cannot increase on reduction
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Size

variable {k K L : Type*} [Field k] [Field K] [Field L] {r W : ℕ}

open BoxMoments BoxMoments.Scaling

variable (D : Scale L) (A : Subfield L)

variable {ι : Type*} [Fintype ι]

theorem lift (x : ι → D.ring) (h : LinearIndependent (ground D A) (D.red ∘ x)) :
    LinearIndependent A (fun i => (x i:L)) := by
  by_contra hn
  obtain ⟨c,hc,hn⟩ := Fintype.not_linearIndependent_iff.mp hn
  obtain ⟨m,a,ha,j,hj⟩ := normalize D A c hn
  have ht : ∑ i, a i * x i = 0 := by
    apply D.ring.subtype_injective
    rw [map_sum,map_zero]
    refine (sum_congr rfl (g := fun i => (m:L)*(c i • (x i:L))) ?_).trans ?_
    · intro i _
      rw [map_mul,show D.ring.subtype (a i) = _ from ha i,mul_assoc]
      rfl
    rw [← mul_sum,hc,mul_zero]
  have hp (i) : (a i:L) ∈ A := (ha i).symm ▸ A.mul_mem m.property (c i).property
  let g (i) : ground D A := ⟨D.red (a i),a i,hp i,rfl⟩
  have he : ∑ i, g i • (D.red ∘ x) i = 0 := by
    have hh := congrArg D.red ht
    rw [map_sum,map_zero] at hh
    simp_rw [map_mul] at hh
    exact hh
  have hv : D.red (a j) = 0 := congrArg Subtype.val (Fintype.linearIndependent_iff.mp h g he j)
  rw [hj,map_one] at hv
  exact one_ne_zero hv

theorem rank (S : Submodule A L) [Module.Finite A S] (y : ι → D.Res)
    (h : LinearIndependent (ground D A) y) (hm : ∀ i, y i ∈ reduction D A S) :
    Fintype.card ι ≤ Module.finrank A S := by
  choose x hx he using fun i => (show ∃ a : D.ring, (a:L) ∈ S ∧ D.red a = y i from hm i)
  have hv : D.red ∘ x = y := funext he
  let v (i) : S := ⟨_,hx i⟩
  have hl : LinearIndependent A v :=
    LinearIndependent.of_comp S.subtype (lift D A x (hv.symm ▸ h))
  exact hl.fintype_card_le_finrank

end BeyondBox.Size
