module

public import BeyondBox.Eliminant.Ordinary

/-!
# High coefficients of a reparametrized pair are a family of ordinary forms
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BeyondBox.Taylor
open scoped Classical

namespace BeyondBox.Eliminant

variable {F E : Type} [Field F] [Field E] {m J N : ℕ}

abbrev Params (J : ℕ) := Path.Slots (Fin 2) J
abbrev Tags (m J : ℕ) := Fin 2 × ↥(Ioc m J)

def order (k : Tags m J) := k.2.val

def high {A : Type} [CommRing A] (x : Params J → A) (k : Tags m J) (z : Fin J → A) :=
  ((Path.paths x k.1).comp (arc z)).coeff (order k)

theorem high_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (x : Params J → A) (k : Tags m J) (z : Fin J → A) :
    φ (high x k z) = high (φ ∘ x) k (φ ∘ z) := by
  rw [high,← coeff_map,map_comp,Path.map_paths,push]
  rfl

theorem paths_linear (a : E) (x y : Params J → E) (k : Fin 2) :
    Path.paths (fun i => a*x i + y i) k = C a * Path.paths x k + Path.paths y k := by
  simp only [Path.paths,map_add,map_mul,add_mul,sum_add_distrib,mul_sum,mul_assoc]

def system (E : Type) [Field E] [CharZero E] (m J : ℕ) :
    Family E (Params J) (Tags m J) J order where
  f := high
  regular := by
    intro k
    refine ⟨high (MvPolynomial.X ∘ Sum.inl) k (MvPolynomial.X ∘ Sum.inr),?_⟩
    intro x z
    rw [value,high_map]
    simp [Function.comp_def]
  linear := by
    intro a x y k z
    rw [high,paths_linear,add_comp,mul_comp,C_comp,coeff_add,coeff_C_mul]
    rfl
  homogeneous := by
    intro x k z a
    rw [high,arc_scale,← comp_assoc,scaled]
    rfl

def readPair (J : ℕ) (f : Fin 2 → E[X]) : Params J → E :=
  fun j => (f j.1).coeff j.2.val

theorem finite (f : Fin 2 → E[X]) (J : ℕ) (i : Fin 2) :
    Same J (Path.paths (readPair J f) i) (f i) := by
  rw [same_iff]
  intro n hn
  exact Path.paths_coeff _ _ ⟨n,Nat.lt_succ_of_le hn⟩

theorem high_read (f : Fin 2 → E[X]) (k : Tags m J) (z : Fin J → E) :
    high (readPair J f) k z = ((f k.1).comp (arc z)).coeff (order k) :=
  same_iff.mp ((finite f J k.1).comp (arc_zero z)) _ (mem_Ioc.mp k.2.property).2

end BeyondBox.Eliminant
