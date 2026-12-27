module

public import BeyondBox.RankSlack.Shares
public import BeyondBox.RankSlack.Region

/-!
# Primitive points passing a prescribed square-divisibility test
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RankSlack

open BeyondBox.GranvilleCount BeyondBox.TwistParameters

open Polynomial BeyondBox.GranvilleTwists BeyondBox.RankStrata

variable {f : ℤ[X]} {n m k : ℕ} {positive : Bool} {P X Y C L : ℝ}

def argument (v : Binary.Domain n f.coeff positive) := Binary.evaluate n f.coeff v.val

lemma test_iff [NeZero (modulus m k)] (hd : f.natDegree ≤ n) (hp : 0 ≤ P)
    {S : Finset (Binary.Domain n f.coeff positive)}
    (hS : ∀ v, v ∈ S ↔ Binary.H v ≤ P) (v : Binary.Domain n f.coeff positive) :
    v ∈ Plane.passing S (fun x => squarePart (argument x))
        (fun a x => |(argument x:ℝ)| ≤ X * (a:ℝ)^2) (m,k) ↔
      reduce (modulus m k) v.val ∈ classes f n m k ∧
      v.val ∈ region f n positive P (X * (m:ℝ)^2) := by
  rw [Plane.passing,mem_filter,hS,classes,modulus_mem hd,region_mem hd hp]
  obtain ⟨h1,h2⟩ := v.property.2
  simp only [argument,Binary.H,h1,ne_eq,not_false_eq_true,true_and]
  tauto

lemma cell_data [NeZero (modulus m k)] (M : Mass f n) (hn : 6 ≤ n)
    (h : RegularForm (realForm f n) n) (hd : f.natDegree ≤ n)
    {S : Finset (Binary.Domain n f.coeff positive)}
    (hS : ∀ v, v ∈ S ↔ Binary.H v ≤ P) (hp : 1 ≤ P) (he : m*k ≠ 0)
    (hC : 16 ≤ C) (A : ℕ → ℝ)
    (harea : realArea (realForm f n) positive P (X*(m:ℝ)^2) = Y * A m)
    (hlat : PlaneLattice (region f n positive P (X*(m:ℝ)^2))
      (realArea (realForm f n) positive P (X*(m:ℝ)^2)) P C) :
    Nonempty (Cells (classes f n m k) S (fun x => squarePart (argument x))
      (fun a x => |(argument x:ℝ)| ≤ X * (a:ℝ)^2)
      (fun a t => M.mass t * A a) (m,k) Y P C (modulus m k)) := by
  have hp' := zero_le_one.trans hp
  refine ⟨{
    vec := Subtype.val
    inj := Subtype.val_injective
    owner := fun v => reduce (modulus m k) v.val
    D := fun _ => region f n positive P (X*(m:ℝ)^2)
    r := id
    area := fun _ => A m
    mass := fun _ => share M m k
    lattice := fun _ _ => harea ▸ hlat
    bounded := ?_
    box := fun _ _ _ hv => region_box h hn hd hp' hv
    unit := ?_
    forward := ?_
    backward := ?_
    residue := fun _ hi => share_sum M he hi
    integral := fun t => share_integral M he (A m) t
  }⟩
  · intro _ _
    rw [← harea]
    exact (area_le _ _ _ _ hp').trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · intro i hi x hx
    have hi' : reduce (modulus m k) x ∈ classes f n m k := by rwa [hx]
    exact ((class_iff (f := f) (n := n) x).mp hi').2
  · intro v hv
    obtain ⟨h1,h2⟩ := (test_iff hd hp' hS v).mp hv
    exact ⟨h1,h2,rfl,v.property.1⟩
  · intro i hi x hx hr hc
    obtain ⟨_,hne,hpos,_⟩ := (region_mem hd hp').mp hx
    let v : Binary.Domain n f.coeff positive := ⟨x,hc,hne,hpos⟩
    refine ⟨v,(test_iff hd hp' hS v).mpr ⟨?_,hx⟩,hr,rfl⟩
    change reduce (modulus m k) x ∈ _
    rw [hr]
    exact hi

end BeyondBox.RankSlack
