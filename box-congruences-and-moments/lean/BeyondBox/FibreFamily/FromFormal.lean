module

public import BeyondBox.FibreFamily.Formal
public import BeyondBox.FibreFamily.Raw

/-!
# Formal contact and its derivative survive truncation at twice the contact length
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K k : Type} [Field K] [Field k] {D : Scale K} {A : Subfield K}
  {r : K} {m b d n a : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m}

namespace Formal

open Precision

variable (T : Formal R γ d b k)

theorem base_eq (ha : a ≤ b+2*m+1) (j : Fin 2) :
    poly K a (T.basePart j) = series K a (PowerSeries.map T.embed (T.base j)) :=
  cut _ _ ha

theorem coeff_eq (ha : a ≤ b+2*m+1) (e : Fin 2 →₀ ℕ) :
    poly K a (T.plane.coeff e) =
      series K a (PowerSeries.map T.embed (T.equation.coeff e)) := by
  rw [T.coeff]
  exact cut _ _ (show a ≤ bound d b m e + 1 by unfold bound; omega)

theorem mapped (ha : a ≤ b+2*m+1) :
    T.plane.map ((poly K a).comp (fixed r).subtype) =
      T.equation.map ((series K a).comp (PowerSeries.map T.embed)) := by
  apply MvPolynomial.ext
  intro e
  rw [MvPolynomial.coeff_map,MvPolynomial.coeff_map]
  exact T.coeff_eq ha e

theorem gradient :
    ∃ j, ¬ X^((d+1)*b+1) ∣ MvPolynomial.eval₂Hom (fixed r).subtype
      T.basePart (MvPolynomial.pderiv j T.plane) := by
  obtain ⟨j,hj⟩ := T.witness
  have hc : (d+1)*b+1 ≤ b+2*m+1 := by
    have := T.freeze
    have := T.short
    rw [add_mul,one_mul]
    omega
  have he := congrArg (MvPolynomial.pderiv j) (T.mapped hc)
  rw [MvPolynomial.pderiv_map,MvPolynomial.pderiv_map] at he
  exact ⟨j,fun h => hj ((Precision.contact he (T.base_eq hc)).mp h)⟩

theorem moved_contact :
    X^(m+(d+1)*b) ∣ MvPolynomial.eval₂Hom (fixed r).subtype
      (fun j => T.basePart j + X^b * (T.motion j).initial) T.plane := by
  have hc : m+(d+1)*b ≤ b+2*m+1 := by
    have := T.freeze
    have := T.short
    rw [add_mul,one_mul]
    omega
  let g (i) := PowerSeries.map T.embed (T.base i) +
    PowerSeries.X^b * ((T.motion i).initial : PowerSeries K)
  refine (Precision.contact (g := g) (T.mapped hc) ?_).mpr T.order
  intro j
  dsimp only [g]
  rw [map_add,map_add,T.base_eq hc,map_mul,map_mul,map_pow,map_pow,poly_X]
  rfl

def raw : Raw R γ d b where
  l := T.l
  freeze := T.freeze
  equation := T.plane
  total := T.degree
  fixed_equation e := by rw [T.coeff]; exact T.original _ _
  pole e := by
    rw [T.coeff]
    exact Precision.retains T.embed (T.pole e) _
  upper e := by
    rw [T.coeff]
    apply (Precision.bound (n := bound d b m e) T.embed (T.equation.coeff e)).trans
    unfold bound
    rw [add_mul,one_mul]
    have := Nat.mul_le_mul_right b (Nat.sub_le d (e 0 + e 1))
    omega
  base := T.basePart
  fixed_base j := T.original _ _
  degree j := Precision.bound _ _
  motion := T.motion
  starts := T.starts
  raw j := (T.motion j).initial
  recover j := (T.motion j).recover
  witness := T.gradient
  order := T.moved_contact

end Formal

end BeyondBox.FibreFamily
