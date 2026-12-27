module

public import BeyondBox.GranvilleTwists.FunctionField

/-!
# Removing the degree-one projections of the fixed double cover
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.GranvilleTwists

/-- A normalized component projecting with degree one to each factor
identifies their coordinates by a fractional linear map. The lift is
an equality in the actual rational function field. -/
structure LiftedGraph (f : ℤ[X]) (n : ℕ) where
  matrix : Mobius
  lift : ProductSquare (rationalForm f) (chart (rationalForm f) n matrix)

theorem LiftedGraph.scales {f : ℤ[X]} {n : ℕ} (L : LiftedGraph f n)
    (hf : Squarefree (rationalForm f)) (hn : f.natDegree ≤ n) (hn' : n ≤ f.natDegree + 1) :
    Scales f n L.matrix := by
  have heq : (rationalForm f).natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) _
  obtain ⟨c,hc,he⟩ := L.lift.scales hf
    ((degree_chart _ _ _).trans (by rw [heq]; exact hn'))
  refine ⟨c,hc,fun u v ↦ ?_⟩
  rw [chart_pullback (show (rationalForm f).natDegree ≤ n by rw [heq]; exact hn),he]
  by_cases hv : v = 0
  · simp only [homogeneous,ite_eq_left hv,coeff_mul_C]
    ring
  · simp only [homogeneous,ite_eq_right hv,eval_mul,eval_C]
    ring

theorem LiftedGraph.excludes {f : ℤ[X]} {k : ℕ} (L : LiftedGraph f (2*k))
    (hf : Squarefree (rationalForm f)) (hn : f.natDegree ≤ 2*k)
    (hn' : 2*k ≤ f.natDegree + 1) {x y : RArg f (2*k)} (he : L.matrix.act x.val = y.val) :
    ¬ (rationalFamily f k hn).collision (x,y) := by
  intro h
  exact h.2 ⟨L.matrix.act, L.matrix, rfl, L.scales hf hn hn'⟩ (Subtype.ext he)

end BeyondBox.GranvilleTwists
