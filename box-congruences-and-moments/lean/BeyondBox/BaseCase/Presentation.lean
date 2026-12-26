module

public import BeyondBox.BaseCase.Rows

/-!
# The chart is a genuine measured polynomial family
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments BeyondBox.Sparse BeyondBox.Height
open scoped Classical

namespace BeyondBox.BaseCase

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (W j)]
  {Λ : Finset (J → ℕ)} {θ : J → ℝ} {F : Family W} {K N d r : ℕ} {α δ σ C : ℝ}
  {p : ℕ} [Fact p.Prime]

namespace Layout

variable (L : Layout ι W Λ)

open Specialization MvPolynomial Systems

def list (c : Entries L.Γ → ZMod p) := univ.toList.map (L.rows c)

omit [Fintype J] [∀ j, Fintype (W j)] in
theorem chart_presents : L.Presents L.chart.family := by
  rintro p hp _ ⟨c,rfl⟩
  let r := L.decode c
  refine ⟨Path.system (L.list r),fun k s hs => ⟨Curves.liftPoint (L.read s),
    fun i => cast_lift _,Curves.good ?_ ?_ ?_⟩⟩
  · intro P hP
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hP
    exact L.supported _ _
  · intro P hP
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hP
    exact (L.roots r _ _).trans (((L.pass _ _).mp hs).1 j)
  intro u hu
  apply (rigid_iff _ _).mp ((L.pass_iff _ _).mp hs).2 u hu.1
  · intro i
    simpa [Witness.point,Cluster.params] using hu.2.1 i
  intro j
  rw [← L.paths]
  exact hu.2.2 _ (List.mem_map.mpr ⟨j,mem_toList.mpr (mem_univ j),rfl⟩)

def encode (c : Entries L.Γ → ZMod p) : L.chart.Param → ZMod p :=
  fun j => c (L.names.symm j)

omit [Fintype J] [∀ j, Fintype (W j)] [Fact p.Prime] in
theorem encode_decode (c : Entries L.Γ → ZMod p) :
    L.decode (L.encode c) = c := by
  funext i
  simp [encode,decode]

end Layout

end BeyondBox.BaseCase
