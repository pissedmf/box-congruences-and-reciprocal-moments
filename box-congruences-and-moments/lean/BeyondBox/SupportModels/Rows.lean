module

public import BeyondBox.SupportModels.Base

/-!
# The measured equations on the support ring
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

open BeyondBox.BaseCase

variable {J ι : Type*} [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] {Λ : Finset (J → ℕ)}
  {S : Scale} {V : Fibre S (Σ j, D j)} {L : Layout ι W Λ}
  {B : Base V} {r K N : ℕ} {G : B.Chart r (L.Slots D)}
  {pairs : FixedPair → Prop}


namespace Rows

open MvPolynomial

variable (L) {P : Parameters S} (M : Families.Model V P r (L.Slots D))

def slot (a : L.Slots D) := M.A.q (X (.inl (.inr a)))

def coeff (a : Systems.Entries L.Γ) := slot L M (.inr (.inr a))

def digit (j : Fin r) (i : Σ j, D j) := M.A.q (X (.inr (j,i)))

def output (j : Fin r) (i : ι) :=
  (∑ d, digit L M j ⟨L.b i,d⟩ * slot L M (.inl ⟨i,d⟩)) + slot L M (.inr (.inl i))

def equation (j : Fin r) (a : L.Γ) := Relative.row (coeff L M) (output L M j) a

def inputs (j : Fin r) : Witness.Vars L.Γ → M.R := Sum.elim (coeff L M) (output L M j)

def test (j : Fin r) := eval₂Hom (Int.castRingHom M.R) (inputs L M j)

/-- The coefficients remain free over the support. Specializing just the
constant column to one makes every equation identically one. -/
theorem active (j : Fin r) (a : L.Γ) : equation L M j a ≠ 0 := by
  have h₀ : (0 : ι → ℕ) ∈ L.Γ := L.window.down _ a.property _ fun _ => Nat.zero_le _
  let b : L.Γ := ⟨0,h₀⟩
  obtain ⟨x,hx⟩ := Families.exists_site V
  let c : L.Slots D → S.ground := Sum.elim 0 (Sum.elim 0 fun e => if e.2 = b then 1 else 0)
  let z : Families.Tuple V r (L.Slots D) := ⟨fun _ => x,c,fun _ => hx⟩
  have h (e) : M.evaluate z (coeff L M (a,e)) = if e = b then 1 else 0 := by
    rw [coeff,slot,Families.Model.evaluate_apply,Families.read,eval₂Hom_X']
    rfl
  intro he
  have hz := congrArg (M.evaluate z) he
  simp only [equation,Relative.row,map_sum,_root_.map_mul,h,map_zero] at hz
  rw [sum_eq_single_of_mem b (mem_univ _)] at hz
  · simp [b,Systems.monomials] at hz
  intro k _ hk
  simp [hk]

theorem witness (j : Fin r) (a : L.Γ) (K : ℕ) :
    ∃ b ∈ Witness.tests L.Γ K, test L M j b ≠ 0 := by
  have hc : Witness.coeff (test L M j) = coeff L M := by
    funext i
    simp [Witness.coeff,test,inputs]
  have hx : Witness.point (test L M j) = output L M j := by
    funext i
    simp [Witness.point,test,inputs]
  apply Relative.witness (j := a)
  rw [hc,hx]
  exact active L M j a

variable {L}

theorem specialize (z : G.Point) (j : Fin r) (a : L.Γ) :
    z.f.val (equation L G.M j a) =
      (Systems.evaluate L.Γ (L.coeff z.c) a (L.matrix z.c (Layout.unflatten D (z.x j))) : ℤ) := by
  have hc (e) : z.f.val (coeff L G.M e) = (L.coeff z.c e:ℚ) := z.reads _
  have hx (i) : z.f.val (output L G.M j i) =
      (L.matrix z.c (Layout.unflatten D (z.x j)) i:ℚ) := by
    have hs (b) : z.f.val (G.M.A.q (X b)) =
        ((Families.put B.D.E.P z.b z.x z.c b:ℤ):ℚ) := z.reads b
    simp only [output,_root_.map_add,map_sum,_root_.map_mul,digit,slot,hs,Layout.matrix,
      Int.cast_add,Int.cast_sum,Int.cast_mul]
    rfl
  simp [equation,Relative.row,Systems.evaluate,Systems.linear,Systems.monomials,hc,hx]

end Rows

end BeyondBox.SupportModels
