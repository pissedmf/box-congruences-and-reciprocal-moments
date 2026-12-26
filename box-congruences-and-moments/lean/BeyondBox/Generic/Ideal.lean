module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Maximal

/-!
# A generic point for a sequence of increasingly dense loci

A section is negligible when it is supported, eventually, on hypersurfaces
of uniformly bounded degree. These sections form a proper ideal as soon
as the nth locus avoids every single hypersurface of degree at most n.
Quotienting by a maximal ideal gives the ambient field.
-/

@[expose] public section

noncomputable section

open MvPolynomial
open scoped Classical

namespace BeyondBox.Generic

variable {ι : Type*} {F : ℕ → Type*} [∀ n, Field (F n)]
  (S : ∀ n, Set (ι → F n))

abbrev Sites := Σ n, S n

abbrev Sections := (x : Sites S) → F x.1

abbrev Base (F : ℕ → Type*) := ∀ n, F n

def const : Base F →+* Sections S := RingHom.pi fun x => Pi.evalRingHom F x.1

def point (i : ι) : Sections S := fun x => x.2.val i

def Dense : Prop := ∀ n, ∀ P : MvPolynomial ι (F n), P ≠ 0 → P.totalDegree ≤ n →
  ∃ x ∈ S n, eval x P ≠ 0

def Thin (v : Sections S) : Prop :=
  ∃ d : ℕ, ∀ n ≥ d, ∃ P : MvPolynomial ι (F n), P ≠ 0 ∧ P.totalDegree ≤ d ∧
    ∀ x : S n, eval x.val P ≠ 0 → v ⟨n,x⟩ = 0

theorem eventually_zero (v : Sections S) (b : ℕ) (h : ∀ n ≥ b, ∀ x : S n, v ⟨n,x⟩ = 0) :
    Thin S v := ⟨b, fun _ hn => ⟨1,one_ne_zero,by simp,fun x _ => h _ hn x⟩⟩

theorem add {v w : Sections S} (hv : Thin S v) (hw : Thin S w) : Thin S (v+w) := by
  obtain ⟨a,ha⟩ := hv
  obtain ⟨b,hb⟩ := hw
  refine ⟨a+b,fun n hn => ?_⟩
  obtain ⟨P,hp,hp',he⟩ := ha n (by omega)
  obtain ⟨Q,hq,hq',hf⟩ := hb n (by omega)
  refine ⟨P*Q,mul_ne_zero hp hq,(totalDegree_mul _ _).trans (Nat.add_le_add hp' hq'),?_⟩
  intro x hx
  rw [map_mul, mul_ne_zero_iff] at hx
  exact (congrArg₂ (· + ·) (he x hx.1) (hf x hx.2)).trans (zero_add _)

def ideal : Ideal (Sections S) where
  carrier := {v | Thin S v}
  zero_mem' := eventually_zero S _ 0 fun _ _ _ => rfl
  add_mem' := add S
  smul_mem' := by
    rintro u v ⟨d,h⟩
    refine ⟨d,fun n hn => ?_⟩
    obtain ⟨P,hp,hd,hz⟩ := h n hn
    refine ⟨P,hp,hd,fun x hx => ?_⟩
    change u ⟨n,x⟩ * v ⟨n,x⟩ = 0
    rw [hz x hx,mul_zero]

theorem proper (h : Dense S) : ideal S ≠ ⊤ := by
  rw [Ideal.ne_top_iff_one]
  rintro ⟨d,hd⟩
  obtain ⟨P,hp,hl,hx⟩ := hd d le_rfl
  obtain ⟨x,he,hn⟩ := h d P hp hl
  exact one_ne_zero (hx ⟨x,he⟩ hn)

def Growing (F : ℕ → Type*) [∀ n, Field (F n)] :=
  ∀ n m : ℕ, 0 < m → m ≤ n → (m : F n) ≠ 0

theorem char_zero {L : Type*} [Field L] (g : Growing F) (q : Sections S →+* L)
    (h : ∀ v, Thin S v → q v = 0) : CharZero L := by
  refine charZero_of_inj_zero fun m hm => ?_
  by_contra hn
  let v : Sections S := fun x => (m : F x.1)⁻¹
  have he : Thin S (1 - m * v) := by
    refine eventually_zero S _ m fun n hmn x => ?_
    change (1 : F n) - (m : F n) * (m : F n)⁻¹ = 0
    rw [mul_inv_cancel₀ (g n m (Nat.pos_of_ne_zero hn) hmn),sub_self]
  have hh := h _ he
  rw [map_sub,map_one,map_mul,map_natCast,hm,zero_mul,sub_zero] at hh
  exact one_ne_zero hh

end BeyondBox.Generic
