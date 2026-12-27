module

public import BeyondBox.CurveValuation.Site
public import BeyondBox.CurveValuation.Local

/-!
# Uniform contact length, pole ratio, characteristic and degree caps
-/

@[expose] public section

noncomputable section

open Filter Finset BeyondBox.Size BeyondBox.FibreFamily BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.CurveValuation

open Geometric

variable {d N : ℕ} {γ : Fin 2 → ℝ} {ζ : ℝ}

/-- The ordinary projective resultant input, used only over
algebraically closed fields of characteristic zero. -/
def ResultantInput : Prop :=
  ∀ L : Type, ∀ [Field L] [CharZero L] [IsAlgClosed L], Eliminant.Family.Projection L

namespace Run

variable (R : Run d N γ ζ)

def sequence : FibreFamily.Sequence R.stream d N γ where
  A i := (R.site i).A
  z i := (R.site i).z
  gauss i := (R.site i).gauss
  root i := (R.site i).r
  m i := (R.site i).m
  b i := (R.site i).b
  prime i := (R.site i).prime
  charField i := (R.site i).charField
  isPrime i := (R.site i).isPrime
  scaling i := (R.site i).scaling
  site i := (R.site i).table.contact
  branch := R.branch
  positive := R.positive
  denominator := R.denominator
  length i := (show 2*N ≤ cutoff d N i by unfold cutoff; omega).trans (R.bound i).length
  large i := (show d^(12*N) ≤ cutoff d N i by unfold cutoff; omega).trans
    (R.bound i).large.le
  growing n := by
    filter_upwards [R.eventually n] with i hi
    exact (show n ≤ cutoff d N i by unfold cutoff; omega).trans_lt (R.bound i).large
  poles i := by
    have h := (R.bound i).weaken (show 1 ≤ cutoff d N i by unfold cutoff; omega)
    simpa only [one_mul] using h.poles.le
  negligible := R.slope
  strict := R.strict

theorem controls (i : ℕ) : Control (R.sequence.site i) := (R.site i).table.control

theorem holds : R.sequence.frozen :=
  ⟨ζ,R.frozen,Eventually.of_forall fun i => (R.bound i).frozen⟩

theorem fixed_tests : Witnesses R.sequence := by
  intro κ hκ
  let s := flags d κ
  have he : ∀ᶠ i in R.stream.l, ∃ p ∈ s, (R.site i).table.passes (flag p) := by
    filter_upwards [R.eventually (κ 0 + κ 1)] with i hi
    refine (R.bound i).tested κ hκ (fun j => ?_)
    have h : κ j ≤ κ 0 + κ 1 := by fin_cases j <;> simp
    exact h.trans (by unfold cutoff; omega)
  obtain ⟨p,hp,ht⟩ := (Ultrafilter.eventually_exists_mem_iff
    (f := R.stream.l) (P := fun p i => (R.site i).table.passes (flag p))
      s.finite_toSet).mp he
  refine ⟨p,hp,?_⟩
  filter_upwards [ht] with i hi
  exact ⟨(R.site i).table,rfl,⟨(R.site i).constant⟩,hi⟩

include R in
theorem impossible (hr : ResultantInput) : False := by
  let := R.stream.char_zero R.sequence.grows
  exact Geometric.impossible R.sequence
    (algebraMap R.stream.Limit (AlgebraicClosure R.stream.Limit)) (hr _)
    R.controls R.holds R.fixed_tests

end Run

/-- Simultaneous finite cutoffs. The contradiction rules out every raw
table with the first low block supplying the indicated large branch. -/
theorem thresholds (hr : ResultantInput) (hd : 0 < d) (hn : 0 < N)
    (hζ : 0 < ζ) (hγ : γ 0+γ 1 < 1) :
    ∃ M : ℕ, ∀ S : Site d γ, S.Fits ζ M →
      ¬ Nonempty (Branch (S.table.motion 0) d N) := by
  by_contra! h
  have hh (i : ℕ) : ∃ S : Site d γ, S.Fits ζ (cutoff d N i) ∧
      Nonempty (Branch (S.table.motion 0) d N) := h _
  choose S hS hB using hh
  exact Run.impossible ⟨S,hS,fun i => (hB i).some,hd,hn,hζ,hγ⟩ hr

end BeyondBox.CurveValuation
