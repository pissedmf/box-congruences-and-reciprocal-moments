module

public import BeyondBox.Size.Admissible

/-!
# Finite contact tables and their tangent actions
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

local instance (i : ι) : Module ℤ (U.F i) := AddCommGroup.toIntModule _

theorem Rows.possible {D : Scale K} {A : Subfield K} {z x : K} {S : Set K}
    (R : Rows D A r)
    (h : ∀ i, ∃ B, Allowed D A z S B ∧ B x = (R.v i:K)) (j : Choices r W) :
    ∃ B, Allowed D A z S B ∧ B x = (↑(candidates R.v j) : K) := by
  rcases j with _|⟨i,j⟩
  · exact h (Fin.last r)
  obtain ⟨B,hb,he⟩ := h i.succ
  obtain ⟨C,hc,hf⟩ := h i.castSucc
  refine ⟨_,hb.mix hc j.val,?_⟩
  rw [add_apply,smul_apply,smul_eq_mul,he,hf]
  exact (compatible D.ring.subtype R.v (W := W) (some (i,j))).symm

theorem Table.live (T : Table V) :
    T.value (W := 0) (fun _ => none) ≠ 0 := by
  intro h
  obtain ⟨δ,hδ,he⟩ := Ideal.Quotient.eq_zero_iff_mem.mp h
  obtain ⟨i,hi⟩ := he.exists
  let R := T.rows i
  let j := Fin.last (T.r i)
  have h₁ : (U.D i).red (R.v j) = 0 := (U.D i).vanishes _ _ hδ hi
  rw [R.reduce] at h₁
  exact R.free ⟨_,R.nz _,h₁⟩

structure Local (T : Table V) where
  X : U.Ring
  Y : U.Ring
  fixed : ∀ i, Set (U.F i)
  first : ∀ᶠ i in U.l, U.read i X ∈ V.S 1 i
  second : ∀ᶠ i in U.l, U.read i Y ∈ V.S 1 i
  rows : ∀ i j, ∃ B, Allowed (U.D i) (V.A i) (V.z i) (fixed i) B ∧
    B (U.read i X) = ((T.rows i).v j : U.F i)
  contact : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in U.l, (U.D i).high (V.z i) 0 ∧
    ∀ B C, Allowed (U.D i) (V.A i) (V.z i) (fixed i) B →
      Allowed (U.D i) (V.A i) (V.z i) (fixed i) C →
      Site (U.D i) (V.z i) (B (U.read i X)) (B (U.read i Y))
        (C (U.read i X)) (C (U.read i Y)) δ

namespace Local

variable {T : Table V} (L : Local T)

def admissible (A : Action U) := ∀ i,
  Allowed (U.D i) (V.A i) (V.z i) (L.fixed i) (A.op i)

theorem realize (j : T.Pick W) :
    ∃ A : Action U, L.admissible A ∧ A.act (U.take L.X) = T.value j := by
  choose B hb he using fun i => (T.rows i).possible (L.rows i) (j i)
  let A : Action U := ⟨B,fun i => (hb i).good⟩
  refine ⟨A,hb,?_⟩
  rw [Action.induced]
  exact congrArg U.take (Subtype.ext (funext he))

end Local

end BeyondBox.Size
