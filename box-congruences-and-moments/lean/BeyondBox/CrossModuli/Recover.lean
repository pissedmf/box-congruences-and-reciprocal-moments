module

public import BeyondBox.CrossModuli.Seeds

/-!
# Recovery of the affine prime assignment from a root
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossModuli

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open BeyondBox.TwistCensus.Branch BeyondBox.TwistEuler

open BeyondBox.TwistCensus BeyondBox.CrossBase

variable {A B : ℤ} (hd : 4*A^3 + 27*B^2 ≠ 0)

variable {L p : ℕ} {x y : Choice A B} {r s : Root} (hL : Large A B L)
  (h : Eligible L x) (hr : r ∈ seeds x)

include h in
theorem label_exists (hp : p ∈ (modulus x).primeFactors) :
    ∃ i, p ∈ (x (some i)).primeFactors := by
  rw [modulus,product_primes _ (fun i => (h.rough (some i)).pos)] at hp
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  exact ⟨i,hi⟩

include hd hL h hr in
theorem affine : r.1 = 1 := by
  have hs := (restricted_mem.mp hr).1
  by_contra hne
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd hne
  have hq := hp'.trans hs.2.1
  obtain ⟨i,hi⟩ := label_exists h (Nat.mem_primeFactors.mpr ⟨hp,hq,h.pos.ne'⟩)
  have hu := hL p ((h.rough (some i)).2 _ hi)
  have hh := down_root hq hs
  have he : down p r = residue p (none : I A B) := by
    symm
    apply tag_eq (prim none) hh
    have heq : (down p r).1 = p := Nat.gcd_eq_left hp'
    simp [Span,heq,vec,Nat.div_self hp.pos]
  exact label_ne A B i ((seed_at h hr hi).symm.trans
    ((paint_iff hd hp hu hh none).mpr he))

include h hr in
theorem recover_prime {i} (hy : Eligible L y) (hs : r ∈ seeds y)
    (he : modulus x = modulus y) (hp : p ∈ (x (some i)).primeFactors) :
    p ∈ (y (some i)).primeFactors := by
  have hu := eligible_factor h hp
  rw [he] at hu
  obtain ⟨j,hj⟩ := label_exists hy hu
  have hij := label_injective A B ((seed_at h hr hp).symm.trans (seed_at hy hs hj))
  exact hij.symm ▸ hj

def triple (x : Choice A B) (r : Root) : Triple := ⟨x none,modulus x,r.2⟩

include hd hL h hr in
theorem recover (hy : Eligible L y) (hs : s ∈ seeds y) (he : triple x r = triple y s) :
    x = y ∧ r = s := by
  have hr' : r = s := Prod.ext ((affine hd hL h hr).trans (affine hd hL hy hs).symm)
    (congrArg Triple.θ he)
  subst s
  have hm : modulus x = modulus y := congrArg Triple.q he
  refine ⟨funext ?_,rfl⟩
  intro i
  cases i with
  | none => exact congrArg Triple.j he
  | some i =>
    have he' : (x (some i)).primeFactors = (y (some i)).primeFactors :=
      Subset.antisymm (fun _ => recover_prime h hr hy hs hm)
        (fun _ => recover_prime hy hs h hr hm.symm)
    have hx := Nat.prod_primeFactors_of_squarefree (h.rough (some i)).1
    rw [he'] at hx
    exact hx.symm.trans (Nat.prod_primeFactors_of_squarefree (hy.rough (some i)).1)

end BeyondBox.CrossModuli
