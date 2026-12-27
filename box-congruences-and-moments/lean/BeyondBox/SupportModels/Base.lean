module

public import BeyondBox.BaseCase.Realization
public import BoxMoments.Relative.Resolution

/-!
# Including the counting modulus in the shared base
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

open MvPolynomial Families

variable {I κ : Type*} {S : Scale} {V : Fibre S I} {r : ℕ}

/-- A distinguished coefficient in the common base, chosen before taking powers. -/
def modulus (S : Scale) : S.source :=
  ⟨fun i => S.N i,show S.Small _ from
    ⟨fun i => S.N i,rfl,1,Eventually.of_forall fun _ => by simp⟩⟩

theorem modulus_ne : S.reduce (modulus S) ≠ 0 := by
  apply Scale.reduce_ne.mpr
  apply Eventually.of_forall
  intro i
  exact Int.natCast_ne_zero.mpr (Nat.lt_trans Nat.one_pos (S.large i)).ne'

/-- The principal smooth chart has the extra factor P. The ordinary diagonal
therefore only needs to be retained where the congruence ideal is a unit. -/
structure Base (V : Fibre S I) where
  D : Families.Patch V
  prime : MvPolynomial (Fin D.E.P.k) ℤ
  value : coefficients D.E.P prime = modulus S
  divides : C prime ∣ D.w

theorem prepare [Finite I] (V : Fibre S I) : Nonempty (Base V) := by
  obtain ⟨w,hw,hs⟩ := smooth_open V
  obtain ⟨P,g,hg⟩ := Families.list (insert (C (modulus S)) (insert w V.equations))
  let E : Encoding V :=
    ⟨P,fun f => g ⟨f,mem_insert_of_mem (mem_insert_of_mem f.property)⟩,fun _ => hg _⟩
  let w' := g ⟨w,mem_insert_of_mem (mem_insert_self ..)⟩
  let a := g ⟨C (modulus S),mem_insert_self ..⟩
  let p := a.coeff 0
  have hp : coefficients P p = modulus S := by
    have e : specializeBase P a = C (modulus S) := hg _
    rw [show coefficients P p = (specializeBase P a).coeff 0 from
      (coeff_map _ _ _).symm,e]
    simp [coeff_C]
  have he : specializeBase E.P w' = w := hg _
  have h : MvPolynomial.map S.reduce (specializeBase E.P (C p : Expression E.P.k I)) ∉ V.ideal := by
    change MvPolynomial.map S.reduce (MvPolynomial.map (coefficients P) (C p)) ∉ V.ideal
    rw [map_C,hp,map_C]
    exact fun h' => V.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ h'
      ((isUnit_iff_ne_zero.mpr modulus_ne).map C))
  obtain ⟨d,hd,_⟩ := Families.dimension V
  let D : Patch V := ⟨E,w',by rwa [he],by rwa [he],d,hd⟩
  exact ⟨D.shrink (C p) h,p,hp,dvd_mul_left _ _⟩

namespace Base

variable (B : Base V)

def readPrime (b : Fin B.D.E.P.k → ℤ) := eval b B.prime

theorem prime_eq (i : ℕ) : B.readPrime (B.D.E.P.values i) = S.N i := by
  rw [readPrime,← read_coefficients,RingHom.comp_apply,B.value]
  rfl

abbrev Prepared (r : ℕ) (κ : Type*) [Fintype κ] :=
  Relative.Prepared B.D r (BaseCase.Layout.empty I κ)

abbrev Chart (r : ℕ) (κ : Type*) [Fintype κ] :=
  Relative.Chart B.D r (BaseCase.Layout.empty I κ)

def affine [Fintype I] [Fintype κ] (r : ℕ) : B.Prepared r κ :=
  Relative.affine _ _ _

end Base

end BeyondBox.SupportModels
