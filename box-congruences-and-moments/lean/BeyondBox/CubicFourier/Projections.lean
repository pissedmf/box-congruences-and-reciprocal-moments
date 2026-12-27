module

public import BeyondBox.CubicFourier.Kernel
public import BeyondBox.Grid.Dimension
public import Mathlib.Data.Fin.VecNotation

/-!
# Rational points of the gradient fibres from polynomial projections
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open SquareAlgebra

variable {p : ℕ} [Fact p.Prime]

abbrev Sheet (p : ℕ) := Σ _ : Plane p, Quad (ZMod (p ^ 2))

def coords (s : Sheet p) : Fin 6 → ZMod p :=
  ![s.1.1, s.1.2, reduce p s.2.1.1, reduce p s.2.1.2, reduce p s.2.2.1, reduce p s.2.2.2]

theorem coords_inj (hp : 5 ≤ p) (b : Quad (Plane (p ^ 2))) (c : ZMod (p ^ 2)) :
    Set.InjOn (coords (p := p)) ↑(rootPacket b c).points := by
  rintro ⟨x,v⟩ hx ⟨y,w⟩ hy e
  have hxy : x = y := Prod.ext (by simpa [coords] using congrFun e 0)
    (by simpa [coords] using congrFun e 1)
  subst y
  simp only [Finset.mem_coe, Packet.points, rootPacket, mem_sigma, mem_univ, true_and,
    mem_product] at hx hy
  have hv : v = w := Prod.ext
    (Prod.ext (root_unique hp hx.1.1 hy.1.1 (by simpa [coords] using congrFun e 2))
      (root_unique hp hx.1.2 hy.1.2 (by simpa [coords] using congrFun e 3)))
    (Prod.ext (root_unique hp hx.2.1 hy.2.1 (by simpa [coords] using congrFun e 4))
      (root_unique hp hx.2.2 hy.2.2 (by simpa [coords] using congrFun e 5)))
  rw [hv]

/-- Only a relation on each pair of coordinates is needed for curves.
For isolated parts each individual coordinate has a relation. -/
structure Projections (P : Packet p (Quad (ZMod (p ^ 2)))) (d : ℕ) where
  degree : ℕ
  bound : (degree + 1) ^ 6 ≤ d
  curves : Finset (Fin d)
  locus : Fin d → Finset (Sheet p)
  value : Fin d → Plane p
  included : ∀ i ∈ curves, locus i ⊆ P.points
  fixed : ∀ i ∈ curves, ∀ x ∈ locus i, P.target x.1 x.2 = value i
  dim_one : ∀ i ∈ curves, BeyondBox.Grid.Relations ((locus i).image coords) 2 degree
  dim_zero : ∀ y, BeyondBox.Grid.Relations
    (((P.points.filter fun x => P.target x.1 x.2 = y) \ curves.biUnion locus).image coords)
      1 degree

private theorem from_relations {S : Finset (Sheet p)} {h d e : ℕ}
    (inj : Set.InjOn (coords (p := p)) ↑S) (hb : (e + 1) ^ 6 ≤ d)
    (hr : BeyondBox.Grid.Relations (S.image coords) (h + 1) e) :
    #S ≤ d * p ^ h := by
  have hw : BeyondBox.Grid.Width (S.image coords) p := by
    intro i
    exact (card_le_univ _).trans (ZMod.card _).le
  have hdim := BeyondBox.Grid.dimension hw hr (Fact.out : p.Prime).pos
  rw [card_image_of_injOn inj] at hdim
  exact hdim.trans (Nat.mul_le_mul_right _ hb)

/-- Polynomial elimination data suffice for both sizes in the stationary phase argument. -/
def Projections.components {b : Quad (Plane (p ^ 2))} {c : ZMod (p ^ 2)} {d : ℕ}
    (R : Projections (rootPacket b c) d) (hp : 5 ≤ p) :
    Components (rootPacket b c).points (fun i => (rootPacket b c).target i.1 i.2) (Fin d) p d where
  curves := R.curves
  locus := R.locus
  value := R.value
  size := by simpa using card_le_univ R.curves
  points i hi := by
    simpa using from_relations (h := 1) (S := R.locus i)
      ((coords_inj hp b c).mono (fun _ hx => R.included i hi hx)) R.bound (R.dim_one i hi)
  constant := R.fixed
  isolated y := by
    have h := from_relations (h := 0) (S :=
      ((rootPacket b c).points.filter fun i => (rootPacket b c).target i.1 i.2 = y) \
        R.curves.biUnion R.locus)
      ((coords_inj hp b c).mono (by
        intro i hi
        exact (mem_filter.mp (mem_sdiff.mp hi).1).1)) R.bound (R.dim_zero y)
    simp only [pow_zero, mul_one] at h
    apply le_trans _ h
    apply Finset.card_le_card
    intro x hx
    simpa only [mem_sdiff, mem_filter, mem_biUnion] using hx

end BeyondBox.CubicFourier
