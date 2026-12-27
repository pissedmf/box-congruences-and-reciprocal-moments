module

public import BeyondBox.SquareAlgebra.Cubic
public import BeyondBox.SquareAlgebra.Residues
public import BeyondBox.Icosahedron.Branch

/-!
# Exact lifting count for the branch cubic
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Icosahedron

variable {p : ℕ} [Fact p.Prime]

theorem unique_R_lift (hp : 5 ≤ p) (d u : ZMod (p ^ 2))
    (h : reduce p (d * J d u) ≠ 0) (v : ZMod p)
    (hv : R (reduce p d) (reduce p u) v = 0) :
    ∃! x, reduce p x = v ∧ R d u x = 0 := by
  rw [map_mul, reduce_J] at h
  exact unique_R_lift_of_simple d u v hv (R_simple _ _ _ (two_ne_zero hp) h hv)

theorem roots_card_eq (hp : 5 ≤ p) (d u : ZMod (p ^ 2))
    (h : reduce p (d * J d u) ≠ 0) :
    #{v : ZMod (p ^ 2) | R d u v = 0} =
    #{v : ZMod p | R (reduce p d) (reduce p u) v = 0} := by
  have hm (x : ZMod (p ^ 2)) (hx : R d u x = 0) :
      R (reduce p d) (reduce p u) (reduce p x) = 0 := by
    rw [← reduce_R, hx, map_zero]
  apply card_bij (fun x _ => reduce p x)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, hm x (mem_filter.mp hx).2⟩
  · intro x hx y hy hxy
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    exact (unique_R_lift hp d u h _ (hm y hy')).unique ⟨hxy, hx'⟩ ⟨rfl, hy'⟩
  · intro v hv
    obtain ⟨x, ⟨hx, hx'⟩, _⟩ := unique_R_lift hp d u h v (mem_filter.mp hv).2
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx'⟩, hx⟩

theorem roots_card (hp : 5 ≤ p) (d u : ZMod (p ^ 2))
    (h : (ZMod.cast (d * J d u) : ZMod p) ≠ 0) :
    #{v : ZMod (p ^ 2) | R d u v = 0} ≤ 3 := by
  rw [roots_card_eq hp d u h]
  exact roots_card_field _ _ (three_ne_zero hp) _ (fun _ hx => (mem_filter.mp hx).2)

theorem roots_card_int (hp : 5 ≤ p) (d u : ℤ) (h : ¬ (p : ℤ) ∣ d * J d u) :
    #{v : ZMod (p ^ 2) | R (d : ZMod (p ^ 2)) u v = 0} ≤ 3 := by
  apply roots_card hp
  rw [← cast_J, ← Int.cast_mul, ← reduce_apply, map_intCast, Ne,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h

end BeyondBox.SquareAlgebra
