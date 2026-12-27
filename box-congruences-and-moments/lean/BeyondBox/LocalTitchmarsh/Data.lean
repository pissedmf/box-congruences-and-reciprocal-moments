module

public import BeyondBox.LocalTitchmarsh.Hull
public import BeyondBox.LocalTitchmarsh.Clipping
public import BeyondBox.LocalTitchmarsh.Weighted
public import BeyondBox.SiftTuples.Tail

/-!
# The common arithmetic tuple space of both comparisons
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

variable {ι : Type*} [Fintype ι] {Q : ℕ} {I : ι → Segment}

def modelTuple (s : ℤ) (x : Option ι → ℕ) := BeyondBox.SiftTuples.model (x none * ∏ i, sides x i) s

abbrev State {ι : Type*} [Fintype ι] (Q : ℕ) (I : ι → Segment) := ↥(ambient Q I)

def ν (s : ℤ) (t : State Q I) := modelTuple s t.val

def μ (s : ℤ) (t : State Q I) := mangoldtValue s t.val

def mark (U : Finset ℕ) (t : State Q I) := valuationOf U (sides t.val)

def displayed (U : Finset ℕ) (g : ℕ → Subboxes I) (t : State Q I) :=
  observe (fun x : State Q I => x.val none)
    (fun q x => inside (g q).val (sides x.val)) (mark U) t

end BeyondBox.LocalTitchmarsh
