module

public import BeyondBox.TwistRank.Regular
public import BeyondBox.TwistRank.Membership

/-!
# A concrete signed primitive orbit chart
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.TwistRank

open BeyondBox.TwistKummer BeyondBox.GranvilleTwists

variable {g h : ℕ} {F : BinaryForm g} {G : BinaryForm h}

abbrev Signs (F : BinaryForm g) := Bool × Regular F

def coordinate (x : Signs F) : ℚ := x.2

def flipSign (i b : Bool) := if i then !b else b

def signedAction (i : Bool × Stabilizer F) (x : Signs F) : Signs F :=
  (flipSign i.1 x.1,i.2.send x.2)

theorem finite_fibers (F : BinaryForm g) (S : Set ℚ) (hs : S.Finite) :
    (coordinate (F := F) ⁻¹' S).Finite := by
  let v (x : Signs F) := (x.1,coordinate x)
  have hi : Function.Injective v := by
    intro x y h
    have hf := congrArg Prod.fst h
    have hs := congrArg Prod.snd h
    exact Prod.ext hf (Subtype.ext hs)
  refine ((Set.finite_univ (α := Bool) |>.prod hs).preimage hi.injOn).subset ?_
  intro x hx
  exact ⟨Set.mem_univ _,hx⟩

def signedSystem (F : BinaryForm g) : Symmetries (Stabilizer F) (Signs F) ℤ where
  twist := fun x => kernel (F.value (coordinate x).num (coordinate x).den)
  H := fun x => max (|(coordinate x).num| : ℤ) ((coordinate x).den : ℤ)
  act := signedAction
  same := by
    intro i x
    exact (i.2.matrix.label i.2.same (i.2.sends x.2) (safe_value x.2.property)).symm
  identity := by
    obtain ⟨i,hi⟩ := Stabilizer.identity_action F
    exact ⟨(false,i),fun x => Prod.ext rfl (hi _)⟩
  closed := by
    intro i j
    obtain ⟨k,hk⟩ := Stabilizer.compose_action i.2 j.2
    refine ⟨(flipSign i.1 j.1,k),fun x => Prod.ext ?_ (hk _)⟩
    change flipSign j.1 (flipSign i.1 x.1) = flipSign (flipSign i.1 j.1) x.1
    cases i.1 <;> cases j.1 <;> cases x.1 <;> rfl
  fixed := Mobius.finite_signed_fixed Stabilizer.matrix Stabilizer.distinct signedAction
    coordinate (finite_fibers F) (fun i x => i.2.sends x.2) (by
      intro i x he
      have h := congrArg Prod.fst he
      change x.1 = !x.1 at h
      exact (show ∀ z : Bool, z ≠ !z by decide) _ h)

def signedChart (F : BinaryForm g) (hg : 2 ≤ g) : Chart (Signs F) ℤ :=
  letI : Finite (Stabilizer F) := Stabilizer.finite_of_genus F hg
  letI := Fintype.ofFinite (Stabilizer F)
  (signedSystem F).chart

theorem signed_orbit (hg : 2 ≤ g) (x y : Signs F) {M : Mobius}
    (he : M.Equivalent F F) (h : M.At (coordinate x) (coordinate y)) :
    y ∈ (signedChart F hg).orbit x := by
  let : Finite (Stabilizer F) := Stabilizer.finite_of_genus F hg
  let := Fintype.ofFinite (Stabilizer F)
  let i := Stabilizer.of_equiv M he
  have hs : i.send x.2 = y.2 := by
    have hi := (Stabilizer.of_equiv M he).sends x.2
    rw [Stabilizer.represent he] at hi
    exact Subtype.ext (M.unique hi h)
  change y ∈ (signedSystem F).images x
  refine label_image.mpr ⟨(flipSign x.1 y.1,i),mem_univ _,Prod.ext ?_ hs⟩
  change flipSign (flipSign x.1 y.1) x.1 = y.1
  cases x.1 <;> cases y.1 <;> rfl

theorem LinearGraph.mono {p q : Prop} (hp : LinearGraph p) (h : p → q) : LinearGraph q := by
  obtain ⟨A,B,u,v,ha,hb,hc,he,hr⟩ := hp
  exact ⟨A,B,u,v,ha,hb,hc,he,fun s hs e => h (hr s hs e)⟩

theorem linear_graph {x : Signs F} {y : Signs G} {good : Prop}
    (M : Mobius) (hm : M.At (coordinate x) (coordinate y))
    (u v : ℚ[X]) (hv : v ≠ 0) (he : u^2 = Mobius.affine F * M.pull G * v^2)
    (h : ∀ N : Mobius, N.Equivalent F G → N.At (coordinate x) (coordinate y) → good) :
    LinearGraph good := by
  have h' := M.regular_pull G
  have hu := h'.upper
  have hl := h'.lower
  exact (M.graph F G h'.squarefree (by omega) u v hv he).mono fun e => h M e hm

end BeyondBox.TwistRank
