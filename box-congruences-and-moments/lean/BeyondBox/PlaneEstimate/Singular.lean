module

public import BeyondBox.PlaneEstimate.Base
public import BeyondBox.ExpansionReduction.Components

/-!
# Bounding the vanishing-gradient sites by a resultant
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.ExpansionReduction
open scoped Classical

namespace BeyondBox.PlaneEstimate

open scoped Polynomial.Bivariate

variable {p d : ℕ} [Fact p.Prime] {F : (Geo p)[X][Y]}

theorem derivative_box (h : BoxDeg F d) : BoxDeg (derivative F) d := by
  refine ⟨(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h.1),swap_degree fun i => ?_⟩
  rw [coeff_derivative,← Nat.cast_add_one]
  exact natDegree_mul_le.trans (by rw [natDegree_natCast,add_zero]; exact (coeff_degree _ _).trans h.2)

theorem derivative_ne (h : BoxDeg F d) (hp : d < p) (hn : F.natDegree ≠ 0) :
    derivative F ≠ 0 := by
  have hc : (F.natDegree : (Geo p)[X]) ≠ 0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff _ p]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) (h.1.trans_lt hp)
  have hf : F ≠ 0 := by rintro rfl; simp at hn
  intro hz
  have ht := congrArg (fun P : (Geo p)[X][Y] => P.coeff (F.natDegree-1)) hz
  change (derivative F).coeff _ = (0 : (Geo p)[X][Y]).coeff _ at ht
  rw [coeff_derivative,← Nat.cast_add_one,Nat.sub_add_cancel (Nat.pos_of_ne_zero hn),
    coeff_natDegree,coeff_zero] at ht
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf) hc ht

/-- On a path-free component each row has at most d points. Apply that
bound only to the at most 2d² roots of the resultant. -/
theorem critical_bound {A B : Finset (ZMod p)} (h : BoxDeg F d) (hp : d < p)
    (hir : Irreducible F) (hf : PathFree F) (hn : F.natDegree ≠ 0) :
    ((sites p A B F).filter fun z =>
      value (derivative F) (up p z.1) (up p z.2) = 0).card ≤ 2*d^3 := by
  let P := resultant F (derivative F)
  have hnd : ¬ F ∣ derivative F := fun he => (natDegree_derivative_lt hn).not_ge
    (natDegree_le_of_dvd he (derivative_ne h hp hn))
  have hP : P ≠ 0 := resultant_nonzero hir hn hnd
  have hd : P.natDegree ≤ 2*d^2 := resultant_degree h (derivative_box h)
  let T := B.filter fun y => P.eval (up p y) = 0
  have ht : T.card ≤ 2*d^2 :=
    (card_root_bound hP (up p).injective.injOn fun _ hy => (mem_filter.mp hy).2).trans hd
  refine (card_group (T := T) (d := d) Prod.snd ?_ ?_).trans
    ((Nat.mul_le_mul_right d ht).trans (by rw [show 2*d^2*d = 2*d^3 by ring]))
  · intro z hz
    obtain ⟨hz,hv⟩ := mem_filter.mp hz
    obtain ⟨hm,he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_product.mp hm).2,resultant_root hn he hv⟩
  intro y _
  refine (card_root_bound (hf.section_ne (up p y)) (f := fun z => up p z.1)
    ?_ ?_).trans (natDegree_map_le.trans h.1)
  · intro v hv w hw hvw
    exact Prod.ext ((up p).injective hvw)
      (((mem_filter.mp hv).2).trans ((mem_filter.mp hw).2).symm)
  · intro w hw
    obtain ⟨hw',hy⟩ := mem_filter.mp hw
    rw [← hy, sectionAt_eval]
    exact (mem_filter.mp (mem_filter.mp hw').1).2

end BeyondBox.PlaneEstimate
