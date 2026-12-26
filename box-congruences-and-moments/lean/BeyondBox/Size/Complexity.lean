module

public import BeyondBox.Size.Parametrization

/-!
# Controlling the rational degree of the coefficients of the selected relation
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Size

variable {ι : Type} {K : Type} [Field K] {b c t v : ℝ} {r W : ℕ}

variable {U : Stream ι}

variable {V : Window U} {a : ℕ}

open Jet

local instance : Module ℤ U.Limit := AddCommGroup.toIntModule _

open Eliminant

namespace Window

def limited (V : Window U) : Subring U.Limit where
  carrier := {x | ∃ a, V.Short a x}
  zero_mem' := ⟨0,V.zero 0⟩
  one_mem' := ⟨0,V.one⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨max a b,(ha.mono (le_max_left _ _)).add (hb.mono (le_max_right _ _))⟩
  neg_mem' := by
    rintro x ⟨a,ha⟩
    exact ⟨a,ha.neg⟩
  mul_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,ha.mul hb⟩

def Ratio (V : Window U) (x : U.Limit) :=
  ∃ a y z, V.Short a y ∧ V.Short a z ∧ z ≠ 0 ∧ y/z = x

theorem controlled (G : Direction U.Limit)
    (hx : V.HasCost G.main G.X 1) (hy : V.HasCost G.main G.Y 1)
    (x : U.Limit) (h : x ∈ G.coeffs) : V.Ratio x := by
  have hl : Subring.closure G.gens ≤ V.limited := by
    apply Subring.closure_le.mpr
    rintro _ ⟨j,rfl|rfl⟩
    · exact ⟨1,hx j⟩
    exact ⟨1,hy j⟩
  obtain ⟨y,h₁,z,h₂,rfl⟩ := Subfield.mem_closure_iff.mp h
  by_cases hz : z = 0
  · rw [hz,div_zero]
    exact ⟨0,0,1,V.zero _,V.one,one_ne_zero,zero_div _⟩
  obtain ⟨a,ha⟩ := hl h₁
  obtain ⟨b,hb⟩ := hl h₂
  exact ⟨max a b,y,z,ha.mono (le_max_left _ _),hb.mono (le_max_right _ _),hz,rfl⟩

end Window

namespace Table

variable (T : Table V) (G : Direction U.Limit) {E : Type}
  [Field E] [CharZero E] [IsAlgClosed E] (φ : U.Limit →+* E)

theorem controlled_curve {C : ℕ} (hg : U.Growing) (h : T.Realizes G) (hc : T.Many C)
    (hx : V.HasCost G.main G.X 1) (hy : V.HasCost G.main G.Y 1)
    (hr : Family.Projection E) :
    ∃ (P : MvPolynomial (Fin 2) U.Limit) (p : Fin 2 → E[X]),
      P ≠ 0 ∧ relations G (2*(4*C+3)) P ∧ (∀ e, V.Ratio (P.coeff e)) ∧
      0 < (p 0).natDegree ∧ (∀ i, (p i).eval 0 = φ (G.XY i)) ∧
      MvPolynomial.aeval p (P.map φ) = 0 := by
  have hs := T.singular G hg h _ (T.wins hc (enough C _ rfl))
  obtain ⟨P,hP,hd,he,hz,hm⟩ := G.small_field hs
  obtain ⟨p,hp,ht,hs⟩ := T.parametrizes G φ hg h hc hr (2*(4*C+3))
  exact ⟨P,p,hP,⟨hd,he,hz⟩,fun e => Window.controlled G hx hy _ (hm e),
    hp,ht,hs P ⟨hd,he,hz⟩⟩

end Table

end BeyondBox.Size
