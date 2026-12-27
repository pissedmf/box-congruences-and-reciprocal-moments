module

public import BeyondBox.SparseApplications.Projection
public import BeyondBox.SparseApplications.Planes

/-!
# Selecting one change of variables and proving the slice hypotheses
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BeyondBox.Slicing
open scoped Classical

namespace BeyondBox.SparseApplications

namespace Projection

variable {ι : Type*} [Fintype ι] {p n m r J k a b q : ℕ} [Fact p.Prime]
  {linear : Bool} {V E : Finset (ι → ZMod p)}
  {A : Finset (ZMod p)} {u : Coord n → ι → Fin (a+1)}

def project (u : Coord n → ι → Fin (a+1)) (x : ι → ZMod p) (i : Coord n) :=
  lin (u i) x

def specialize (H : MvPolynomial (Fin n) (MvPolynomial (Fin q) (ZMod p)))
    (v : Fin q → Fin (b+1)) : MvPolynomial (Fin n) (ZMod p) :=
  MvPolynomial.map (eval fun i => ((v i).val : ZMod p)) H

/-- Geometric conditions on the projected hypersurface. The first test
excludes singular changes of basis, zero leading coefficient and,
when appropriate, the pure powers at infinity. The second is an
irreducibility test in the matrix variables and the slice variables. -/
structure Birational (V : Finset (ι → ZMod p)) (u : Coord n → ι → Fin (a+1))
    (q b d r J : ℕ) (linear : Bool) where
  index : Coord n × Coord n ≃ Fin q
  finite : Fibres V (project u) d
  openTest : MvPolynomial (Fin q) (ZMod p)
  bertini : MvPolynomial (Fin n) (MvPolynomial (Fin q) (ZMod p))
  nonzero : openTest ≠ 0
  irreducible : bertini ≠ 0
  cap : ∀ i ∈ bertini.support, openTest.totalDegree + (bertini.coeff i).totalDegree ≤ b
  complexity : bertini.totalDegree ≤ J
  valid : ∀ v : Fin q → Fin (b+1), eval (fun i => ((v i).val : ZMod p)) openTest ≠ 0 →
    Function.Injective (change (p := p) index v) ∧
    Nonempty (Planes V (change index v ∘ project u) (specialize bertini v) d r linear)

omit [Fintype ι] in
theorem degree_map {R T σ : Type*} [CommSemiring R] [CommSemiring T]
    (φ : R →+* T) (P : MvPolynomial σ R) :
    (MvPolynomial.map φ P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

omit [Fintype ι] in
theorem lift_test (P : MvPolynomial (Fin q) (ZMod p))
    (v : Fin q → Fin (b+1)) (h : eval (fun i => ((v i).val : Curves.Closure p))
      (MvPolynomial.map (algebraMap (ZMod p) (Curves.Closure p)) P) ≠ 0) :
    eval (fun i => ((v i).val : ZMod p)) P ≠ 0 := by
  let i := algebraMap (ZMod p) (Curves.Closure p)
  intro hz
  have he := congrArg i hz
  rw [map_zero,eval₂_comp] at he
  apply h
  rw [eval_map]
  simpa only [Function.comp_def,map_natCast,i] using he

def expanded (ι : Type*) [Fintype ι] (n a b : ℕ) (A : Finset (ZMod p)) :=
  alphabet (Fintype.card (Coord n) * b) (alphabet (Fintype.card ι * a) A)

theorem charts (Y : Birational V u q b (m+1) r J linear)
    (he : E ⊆ V) (hs : (expanded ι n a b A).Nonempty)
    (hx : ∀ x ∈ E, ∀ i, x i ∈ A) (k : ℕ) :
    Charts (expanded ι n a b A) E q b n k (m+1) r J linear
      ((m+1 : ℕ) : ℝ) (project u) := by
  obtain ⟨j,hj⟩ := support_nonempty.mpr Y.irreducible
  let P := Y.openTest * Y.bertini.coeff j
  let i := algebraMap (ZMod p) (Curves.Closure p)
  have hp : P ≠ 0 := mul_ne_zero Y.nonzero (mem_support_iff.mp hj)
  refine ⟨Y.index,MvPolynomial.map i P,?_,(degree_map _ _).trans
    ((totalDegree_mul _ _).trans (Y.cap j hj)),?_⟩
  · exact fun h => hp ((map_injective i i.injective) (h.trans (map_zero _).symm))
  intro v hv
  have ht := lift_test P v hv
  rw [show P = Y.openTest * _ from rfl,map_mul,mul_ne_zero_iff] at ht
  obtain ⟨hin,⟨H⟩⟩ := Y.valid v ht.1
  have hn : specialize Y.bertini v ≠ 0 := by
    intro heq
    apply ht.2
    rw [← coeff_map,show MvPolynomial.map _ Y.bertini = _ from heq]
    simp
  have hd : (specialize Y.bertini v).totalDegree ≤ J :=
    (degree_map _ _).trans Y.complexity
  refine data H (fibres_comp Y.finite hin) hn hd he hs ?_ k
  exact fun x h i => two_changes u (fun j => v (Y.index (i,j))) x (hx x h)

end Projection

end BeyondBox.SparseApplications
