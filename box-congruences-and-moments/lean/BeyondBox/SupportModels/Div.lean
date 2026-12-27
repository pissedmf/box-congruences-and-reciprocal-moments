module

public import BeyondBox.SupportModels.Allowance

/-!
# Principalized equations and witness products for measured outputs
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


namespace Congruence

open Relative Birational

variable (L) (B) (G)

def evaluation (z : G.Point) (i : Option (Fin r × L.Γ)) : ℤ :=
  match i with
  | none => B.readPrime z.b
  | some (j,a) => Systems.evaluate L.Γ (L.coeff z.c) a (L.matrix z.c (Layout.unflatten D (z.x j)))

def witness (z : G.Point) (j : Fin r) :=
  Witness.specialize (L.coeff z.c) (L.matrix z.c (Layout.unflatten D (z.x j)))

def products (z : G.Point) (w : Paths.Word L.Γ K r N) : ℤ :=
  ∏ l, ∏ i, witness L B G z i (w l i).val

def joined (K N : ℕ) (z : G.Point) :
    Option (Fin r × L.Γ) ⊕ Paths.Word L.Γ K r N → ℤ :=
  Sum.elim (evaluation L B G z) (products L B G z)

def clean (K p : ℕ) (z : G.Point) :=
  ∀ j, ∃ b ∈ Witness.tests L.Γ K, ¬p ∣ (witness L B G z j b).natAbs

theorem unit (N : ℕ) {p : ℕ} (hp : p.Prime) (z : G.Point)
    (h : clean L B G K p z) : Metrics.HasUnit p (joined L B G K N z) := by
  choose b hb he using h
  let w : Paths.Word L.Γ K r N := fun _ i => ⟨b i,hb i⟩
  refine ⟨Sum.inr w,?_⟩
  change ¬p ∣ Int.natAbsHom (∏ l, ∏ i, witness L B G z i (w l i).val)
  rw [map_prod,hp.prime.dvd_finsetProd_iff]
  rintro ⟨l,_,hl⟩
  rw [map_prod,hp.prime.dvd_finsetProd_iff] at hl
  obtain ⟨i,_,hi⟩ := hl
  exact he i hi

variable {L B G} [Fintype J]

/-- Two ordinary lists of generators on the resolved model. -/
structure Ideals (L : Layout ι W Λ) (B : Base V) {G : B.Chart r (L.Slots D)}
    (R : Resolution pairs G) (T : Coordinates R.B) (K N : ℕ) where
  Z : Zeros R.B (evaluation L B G)
  A : Orders L T
  original : Generators ((differenceSection R.B Z.F (A.allowance K N)).product
      (nestedSection (B := R.B) Z.nonnegative (A.effective K N)))
    (fun _ _ => True) (evaluation L B G)
  added : Generators (nestedSection (B := R.B) Z.nonnegative (A.effective K N))
    (fun _ _ => True) (joined L B G K N)

namespace Ideals

variable {R : Resolution pairs G} {T : Coordinates R.B} (H : Ideals L B R T K N)

def corrected := differenceSection R.B H.Z.F (H.A.allowance K N)

def frames : Metrics.Frames H.corrected.norm (clean L B G K) (evaluation L B G) :=
  Metrics.remove_unit H.original.frames H.added.frames (fun _ hp => unit L B G N hp)

theorem order {p : ℕ} (hp : p.Prime) (h : p ∉ H.frames.bad)
    (z : G.Point) (hP : B.readPrime z.b = p) (hc : clean L B G K p z)
    (hv : ∀ j, (p:ℤ) ∣ evaluation L B G z (some j)) :
    H.corrected.norm p z = (p:ℝ)⁻¹ := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,hi,hm⟩ := H.frames.integral p h hp z hc
  have hd : ∀ j, (p:ℤ) ∣ evaluation L B G z j := by
    rintro (_|j)
    · exact dvd_of_eq hP.symm
    exact hv j
  have hu := Metrics.size_le (a := 1) hp (show (p:ℤ)^1 ∣ evaluation L B G z i by
    rw [pow_one]; exact hd _)
  rw [pow_one] at hu
  have he : Metrics.size p (evaluation L B G z none) = (p:ℝ)⁻¹ := by
    simp only [evaluation,hP,Metrics.size,Int.cast_natCast,padicNorm.padicNorm_p hp.one_lt,
      Rat.cast_inv,Rat.cast_natCast]
  exact le_antisymm (hi ▸ hu) (he.symm.trans_le ((hm none).trans_eq hi))

end Ideals

end Congruence

end BeyondBox.SupportModels
