module

public import BeyondBox.CrossModuli.Labels

/-!
# The product modulus of an independent assignment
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


theorem squarefree_product {ι : Type*} (f : ι → ℕ) (hs : ∀ i, Squarefree (f i))
    (hc : Pairwise fun i j => (f i).Coprime (f j)) (S : Finset ι) :
    Squarefree (∏ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, Nat.squarefree_mul_iff]
    exact ⟨Nat.coprime_prod_right_iff.mpr fun j hj => hc (ne_of_mem_of_not_mem hj hi).symm,hs i,ih⟩

theorem product_primes {ι : Type*} [Fintype ι] (f : ι → ℕ) (hs : ∀ i, 0 < f i) :
    (∏ i, f i).primeFactors = univ.biUnion (fun i => (f i).primeFactors) := by
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero (prod_pos fun i _ => hs i).ne',mem_biUnion]
  constructor
  · rintro ⟨hp,hd⟩
    obtain ⟨i,hi,hi'⟩ := (hp.prime.dvd_finsetProd_iff f).mp hd
    exact ⟨i,hi,Nat.mem_primeFactors.mpr ⟨hp,hi',(hs i).ne'⟩⟩
  · rintro ⟨i,hi,h⟩
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
    exact ⟨hp,hd.trans (dvd_prod_of_mem f hi)⟩

def modulus (x : Choice A B) := ∏ i, x (some i)

theorem joint (x : Choice A B) : ∏ i, x i = x none * modulus x := Fintype.prod_option x

variable {x : Choice A B} {L : ℕ}

structure Eligible (L : ℕ) (x : Choice A B) : Prop where
  rough : ∀ i, Rough L (x i)
  independent : Independent x

theorem eligible {T : Slot A B → ℝ} (h : x ∈ survivors L T) : Eligible L x :=
  ⟨rough_at (mem_filter.mp h).1,(mem_filter.mp h).2⟩

theorem Eligible.split (h : Eligible L x) :
    (x none).Coprime (modulus x) ∧ Squarefree (x none) ∧ Squarefree (modulus x) := by
  apply Nat.squarefree_mul_iff.mp
  rw [← joint]
  exact squarefree_product x (fun i => (h.rough i).1) h.independent.1 _

theorem Eligible.pos (h : Eligible L x) : 0 < modulus x := Nat.pos_of_ne_zero h.split.2.2.ne_zero

theorem Eligible.rough_q (h : Eligible L x) : Rough L (modulus x) := by
  refine ⟨h.split.2.2,fun p hp => ?_⟩
  rw [modulus,product_primes _ (fun i => (h.rough (some i)).pos)] at hp
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  exact (h.rough (some i)).2 _ hi

theorem Eligible.away (h : Eligible L x) : (x none * modulus x).Coprime (primorial L) := by
  rw [← joint]
  apply Nat.coprime_of_dvd'
  intro p hp hx hp'
  obtain ⟨i,_,hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hx
  have hL := (h.rough i).2 p (Nat.mem_primeFactors.mpr ⟨hp,hi,(h.rough i).pos.ne'⟩)
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hp',primorial_ne_zero L⟩
  rw [primeFactors_primorial] at hmem
  exact (hL.not_ge (Nat.mem_primesLE.mp hmem).1).elim

theorem Eligible.distinct (h : Eligible L x) {i j} {p : ℕ}
    (hi : p ∈ (x i).primeFactors) (hj : p ∈ (x j).primeFactors) : i = j := by
  obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp hi
  by_contra hne
  have hh := (h.independent.1 hne).of_dvd_left hp'
  exact hp.coprime_iff_not_dvd.mp hh (Nat.mem_primeFactors.mp hj).2.1

end BeyondBox.CrossModuli
