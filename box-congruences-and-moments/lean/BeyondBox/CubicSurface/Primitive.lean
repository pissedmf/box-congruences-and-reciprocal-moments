module

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Tactic.Ring

/-!
# Primitive equations for projections of an irreducible graph
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicSurface

open MvPolynomial

abbrev Poly (k : Type*) [CommRing k] (m : ℕ) := MvPolynomial (Fin m) k
abbrev Mixed (k : Type*) [CommRing k] (m n : ℕ) := Poly (Poly k m) n

variable {k K : Type*} [Field k] [Field K] {m n : ℕ}

/-- No positive-degree common factor of all the coefficients. -/
def Primitive (P : Mixed k m n) : Prop :=
  ∀ g : Poly k m, (∀ i, g ∣ P.coeff i) → g.totalDegree = 0

def value (ι : k →+* K) (t : Fin m → K) (z : Fin n → K) :=
  eval₂Hom (eval₂Hom ι t) z

variable {A : Type*} (ι : k →+* K) (S : Set A)
    (t : A → Fin m → K) (z : A → Fin n → K)

/-- Algebraic independence of the selected base coordinates. -/
def Dominant : Prop :=
  ∀ g : Poly k m, (∀ x ∈ S, eval₂Hom ι (t x) g = 0) → g = 0

def NoProduct : Prop :=
  ∀ (g : Poly k m) (Q : Mixed k m n),
    (∀ x ∈ S, eval₂Hom ι (t x) g * value ι (t x) (z x) Q = 0) →
    (∀ x ∈ S, eval₂Hom ι (t x) g = 0) ∨ (∀ x ∈ S, value ι (t x) (z x) Q = 0)

structure Relation (B D : ℕ) (P : Mixed k m n) : Prop where
  nonzero : P ≠ 0
  outer : P.totalDegree ≤ B
  inner : ∀ j, (P.coeff j).totalDegree ≤ D
  zero : ∀ x ∈ S, value ι (t x) (z x) P = 0

variable {ι S t z} {B D : ℕ}

/-- Take the least possible bound on the degrees in the base variables.
Dividing out any common factor of positive degree improves that bound. -/
theorem primitive_relation (hd : Dominant ι S t) (hi : NoProduct ι S t z)
    (h : ∃ P, Relation ι S t z B D P) :
    ∃ P, Relation ι S t z B D P ∧ Primitive P := by
  let good := fun d => ∃ P, Relation ι S t z B d P
  have ex : ∃ d, good d := ⟨D,h⟩
  obtain ⟨P,hP⟩ := Nat.find_spec ex
  have hD : Nat.find ex ≤ D := Nat.find_min' ex h
  refine ⟨P,⟨hP.nonzero,hP.outer,fun i => (hP.inner i).trans hD,hP.zero⟩,?_⟩
  intro g hg
  obtain ⟨Q,hq⟩ := (C_dvd_iff_dvd_coeff g P).mpr hg
  have hne : C g * Q ≠ 0 := hq ▸ hP.nonzero
  obtain ⟨hc,hn⟩ := mul_ne_zero_iff.mp hne
  have h0 := C_ne_zero.mp hc
  have hr : ∀ x ∈ S, value ι (t x) (z x) Q = 0 := by
    apply Or.resolve_left (hi g Q ?_) (fun h => h0 (hd _ h))
    intro x hx
    have e := hP.zero x hx
    rw [hq,map_mul] at e
    simpa only [value,eval₂Hom_C] using e
  have hout := (totalDegree_le_of_dvd_of_isDomain (show Q ∣ P by rw [hq]; exact dvd_mul_left _ _)
    hP.nonzero).trans hP.outer
  have hin (j) (hj : Q.coeff j ≠ 0) :
      g.totalDegree + (Q.coeff j).totalDegree ≤ Nat.find ex := by
    have e := hP.inner j
    rw [hq,coeff_C_mul,totalDegree_mul_of_isDomain h0 hj] at e
    exact e
  have hh : good (Nat.find ex - g.totalDegree) := by
    refine ⟨Q,hn,hout,?_,hr⟩
    intro j
    by_cases e : Q.coeff j = 0
    · simp [e]
    have := hin j e
    omega
  have minimal := Nat.find_min' ex hh
  obtain ⟨j,hj⟩ := MvPolynomial.support_nonempty.mpr hn
  have := hin j (mem_support_iff.mp hj)
  omega

theorem specialized_degree (P : Mixed k m n) (u : Fin m → k) :
    (P.map (eval u)).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem specialized_zero {P : Mixed k m n} (h : Relation ι S t z B D P)
    {x : A} (hx : x ∈ S) {u : Fin m → k} {v : Fin n → k}
    (ht : t x = ι ∘ u) (hz : z x = ι ∘ v) : eval v (P.map (eval u)) = 0 := by
  apply ι.injective
  rw [map_zero,eval₂_comp,eval₂_map]
  have he : ι.comp (eval u) = eval₂Hom ι (t x) := by
    apply RingHom.ext
    intro f
    exact (eval₂_comp ι u f).trans (by rw [ht]; rfl)
  rw [he,← hz]
  exact h.zero x hx

end BeyondBox.CubicSurface
