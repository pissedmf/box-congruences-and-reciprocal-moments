module

public import BeyondBox.Specialization.Present
public import BeyondBox.Grid.Avoid

/-!
# Selecting an isolated point without charging the open tests

We specify the finite projection, arithmetic Nullstellensatz and
height data used by the lifting argument. The component and its
projection are attached to the closed system alone. The grid used
for avoidance has polynomial size independent of the test degree.
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.Specialization.Chart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D K : ι → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {p : ℕ}

variable {G : Chart K} {s : ∀ i, Widths (D i)} {a : Maps D K p}
  {E : Finset (Digits D)} {k : ℕ} {A B : Type*} [CommRing A] [CommRing B]

abbrev Omega := AlgebraicClosure ℚ

/-- A bounded presentation of the coordinates over a common order. -/
def Point.Coordinates (x : G.Point D Omega) (M n e : ℕ) : Prop :=
  ∃ (f : ℤ[X]) (N : ℕ), 0 < N ∧ N ≤ M^e ∧ f.Monic ∧ 0 < f.natDegree ∧
    f.natDegree ≤ n ∧ (∀ j < f.natDegree, (f.coeff j).natAbs ≤ M^e) ∧
    ∃ (y : G.Point D (Model f N)) (g : Model f N →+* Omega),
      Function.Injective g ∧ y.postcompose g = x

/-- Component cover and surjective projections, e.g. from linear
Noether normalization. The empty closed system of points is allowed. -/
structure Projection (G : Chart K) (D : ι → Type*) (E : Finset (Digits D)) where
  covers : Finset (Set (G.Point D Omega))
  complete : ∀ x : G.Point D Omega, x.Closed E ↔ ∃ C ∈ covers, x ∈ C
  dim : covers → ℕ
  proj : ∀ C, G.Point D Omega → (Fin (dim C) → Omega)
  onto : ∀ C z, ∃ x ∈ C.val, proj C x = z

namespace Projection

variable (Y : G.Projection D E) (J : G.Selection s a E k)

/-- The integral consequence needed from an arithmetic Nullstellensatz.
The product has only one factor per component of the closed system. -/
def Certificate (M b : ℕ) : Prop :=
  ∀ u : Y.covers → Slot s a E,
    (∀ x : G.Point D Omega, x.Closed E → ∏ C, J.atSlot x (u C) = 0) →
    ∃ N r : ℕ, 0 < N ∧ N ≤ M^b ∧
      ∀ x : G.Point D (ZMod p), x.Closed E →
        (N : ZMod p) * (∏ C, J.atSlot x (u C)) ^ r = 0

/-- A degree bound for the projection of each proper section. -/
def Images (t : ℕ) : Prop :=
  ∀ (C : Y.covers) (j : Slot s a E), (∃ x ∈ C.val, J.atSlot x j ≠ 0) →
    ∃ P : MvPolynomial (Fin (Y.dim C)) Omega, P ≠ 0 ∧ P.totalDegree ≤ t ∧
      ∀ x ∈ C.val, J.atSlot x j = 0 → MvPolynomial.eval (Y.proj C x) P = 0

def Low (M : ℕ) (C : Y.covers) (x : G.Point D Omega) : Prop :=
  ∃ z : Fin (Y.dim C) → Fin (M^3), Y.proj C x = fun i => ((z i).val : Omega)

/-- The projection and point-height inputs are independent of k. -/
def Heights (M n e : ℕ) : Prop :=
  ∀ C, ∀ x ∈ C.val, Y.Low M C x → Point.Coordinates x M n e

/-- A height estimate for each nonvanishing test separately. -/
def ValuesBounded (M t : ℕ) : Prop :=
  ∀ C, ∀ x ∈ C.val, Y.Low M C x →
    ∀ j, J.atSlot x j ≠ 0 → BoundedValue M t (J.atSlot x j)

variable {Y J}

omit [Fintype ι] [DecidableEq ι] in
theorem permissible [Fact p.Prime] {M b : ℕ} (hp : M^b < p)
    (hc : Y.Certificate J M b) (x : G.Point D (ZMod p))
    (hx : x.Closed E) (h : ∀ j, IsUnit (J.atSlot x j)) :
    ∃ C : Y.covers, ∀ j, ∃ y ∈ C.val, J.atSlot y j ≠ 0 := by
  by_contra! hfail
  choose u hu using hfail
  have hz (y : G.Point D Omega) (hy : y.Closed E) : ∏ C, J.atSlot y (u C) = 0 := by
    obtain ⟨C,hC,hCy⟩ := (Y.complete y).mp hy
    exact prod_eq_zero (mem_univ (⟨C,hC⟩ : Y.covers)) (hu _ _ hCy)
  obtain ⟨N,r,hn,hn',he⟩ := hc u hz
  have hnz : (N : ZMod p) ≠ 0 := fun he =>
    (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff _ _).mp he)).not_gt (hn'.trans_lt hp)
  exact (mul_ne_zero hnz (pow_ne_zero r (prod_ne_zero_iff.mpr
    fun C _ => (h (u C)).ne_zero))) (he x hx)

end Projection

end BeyondBox.Specialization.Chart
