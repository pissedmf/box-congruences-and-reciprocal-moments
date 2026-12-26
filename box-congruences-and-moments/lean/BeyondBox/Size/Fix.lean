module

public import BeyondBox.Size.Pivot

/-!
# Specialization of first variations over a fixed root of the base parameter
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Size

variable {K : Type} [Field K] {r : ℕ}
  {D : Scale K} {A : Subfield K} {x z : K} {S : Set K} {T : D.Res}

theorem cancel {B C : Derivation ℤ K K} (h : Allowed D A z S B) (g : Allowed D A z S C)
    (c b d : D.ring) (hc : (c:K) ∈ A)
    (hb : B x = (b:K)) (hd : C x = (d:K))
    (u : K) (he : (c:K) * B u + C u = 0) :
    ∃ M, Allowed D A z (insert u S) M ∧ M x = (↑(c*b+d):K) := by
  have ha := (h.times hc (D.nonnegative _)).add g
  refine ⟨_,⟨ha.good,ha.ground,ha.fixed,?_⟩,?_⟩
  · intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl|h₁
    · rw [add_apply,smul_apply,smul_eq_mul]
      exact he
    exact ha.kills _ h₁
  rw [add_apply,smul_apply,smul_eq_mul,hb,hd]
  rfl

theorem Indep.fix (h : Indep D A x z S (r+1)) {u : K} (hu : u ∈ A) :
    Indep D A x z (insert u S) r := by
  obtain ⟨t,ht,p,hp,he⟩ := h
  choose B hb b h₁ h₂ using he
  obtain ⟨j,c,hc⟩ := pivot (fun i => B i u) (fun i => (hb i).ground _ hu) D
  let a : Fin (r+1+1) → ground D A := fun i =>
    ⟨D.red (c i),c i,(hc i).1,rfl⟩
  refine ⟨t,ht,_,shear hp j a,?_⟩
  intro i
  let l := j.succAbove i
  obtain ⟨M,hM,hm⟩ := cancel (hb j) (hb l) (c l) _ _ (hc l).1
    (h₁ j) (h₁ l) u (hc l).2
  refine ⟨M,hM,_,hm,?_⟩
  rw [map_add,map_mul,h₂,h₂,map_add,map_smul]
  rfl

end BeyondBox.Size
