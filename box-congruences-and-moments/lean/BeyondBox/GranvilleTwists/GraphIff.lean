module

public import BeyondBox.GranvilleTwists.PGL
public import BeyondBox.GranvilleTwists.RationalGroup

/-!
# Every square-scaling projective symmetry lifts to the fixed cover
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.GranvilleTwists

variable {f : ℤ[X]} {k : ℕ} {M : Mobius}

theorem Scales.lift (hn : f.natDegree ≤ 2*k) (hf : rationalForm f ≠ 0)
    (h : Scales f (2*k) M) :
    ProductSquare (rationalForm f) (chart (rationalForm f) (2*k) M) := by
  obtain ⟨c,hc,h⟩ := h
  have hd : (rationalForm f).natDegree ≤ 2*k :=
    (natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ)) f).le.trans hn
  have he : chart (rationalForm f) (2*k) M = rationalForm f * C (c^2) := by
    apply Polynomial.funext
    intro t
    rw [chart_eval hd,h]
    simp [homogeneous]
  rw [he]
  refine ⟨ratMap (rationalForm f) * ratMap (C c),mul_ne_zero
    (RatFunc.algebraMap_ne_zero hf) (RatFunc.algebraMap_ne_zero (C_ne_zero.mpr hc)),?_⟩
  rw [map_mul,map_pow,map_pow]
  ring

theorem scales_iff_lift (hn : f.natDegree ≤ 2*k) (hn' : 2*k ≤ f.natDegree+1)
    (hf : Squarefree (rationalForm f)) :
    Scales f (2*k) M ↔ ∃ L : LiftedGraph f (2*k), L.matrix.act = M.act := by
  constructor
  · intro h
    exact ⟨⟨M,h.lift hn hf.ne_zero⟩,rfl⟩
  rintro ⟨L,he⟩
  exact (L.scales hf hn hn').transfer hn he

end BeyondBox.GranvilleTwists
