module

public import BeyondBox.TwistProjection.Points

/-!
# Positivity away from torsion using the rational height box
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.TwistProjection

open TwistAsymptotic

variable {A B : ℤ} {h : 4*A^3+27*B^2 ≠ 0} {d : ℕ} {c X : ℝ}

namespace Coordinates

variable (D : Coordinates h d) {P : D.G}

theorem height_positive (hd : d ∈ positiveTwists X) (hq : D.Quadratic)
    (hP : D.q P ≠ 0) : 0 < D.H P := by
  by_contra! ht
  obtain ⟨i,hi⟩ : ∃ i, D.q P i ≠ 0 := by
    by_contra! hz
    exact hP (funext hz)
  obtain ⟨hp,_,hs⟩ := positiveTwists_mem.mp hd
  let S := coordinateBox (Real.exp (2*canonicalC A B))
  let f (n : ℕ) := (n+1) • P
  have eqm (n : ℕ) : D.q (f n) i = ((n:ℤ)+1)*D.q P i := by
    simp only [f,map_nsmul,Pi.smul_apply,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hn (n : ℕ) : f n ≠ 0 := by
    intro hz
    have hh := eqm n
    rw [hz,map_zero,Pi.zero_apply] at hh
    exact mul_ne_zero (by omega) hi hh.symm
  have hm (n : ℕ) : D.x (f n) ∈ S := by
    obtain ⟨y,he,-⟩ := D.affine _ (hn n)
    have hb := (height_data h).lower d hp hs _ _ (on_iff.mp he)
    have hc : D.H (f n) ≤ 0 := by
      rw [show f n = (n+1) • P from rfl,hq]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht
    rw [D.H_eq (hn n)] at hc
    have hx : 0 < naive (D.x (f n)) :=
      lt_of_lt_of_le (by exact_mod_cast (D.x (f n)).den_pos) (le_max_right _ _)
    exact coordinateBox_mem ((Real.log_le_iff_le_exp hx).mp (by linarith))
  let g : Fin (S.card + 1) → ↥S := fun n => ⟨D.x (f n),hm n⟩
  have hg : Function.Injective g := by
    intro n m e
    have hx : D.x (f n) = D.x (f m) := congrArg Subtype.val e
    rcases D.detects hp (hn _) (hn _) hx with he|he
    · have hy := congrArg (fun R => D.q R i) he
      change D.q (f n) i = D.q (f m) i at hy
      rw [eqm,eqm] at hy
      have := mul_right_cancel₀ hi hy
      exact Fin.ext (by omega)
    · have hy := congrArg (fun R => D.q R i) he
      change D.q (f n) i = D.q (-(f m)) i at hy
      rw [map_neg,Pi.neg_apply,eqm,eqm,← neg_mul] at hy
      have := mul_right_cancel₀ hi hy
      omega
  have := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fin,Fintype.card_coe] at this
  omega

/-- The row at multiplier k really imposes the divided height cutoff. -/
theorem row_iff (hd : d ∈ positiveTwists X) (hq : D.Quadratic) (k : ℕ) (x : ℚ) :
    x ∈ rescale (rows A B) c X k d ↔
      ∃ P : D.G, D.q P ≠ 0 ∧ D.x P = x ∧ D.H P ≤ c*Real.log d / (k : ℝ)^2 := by
  rw [rescale,rows,pointRows_mem (height_data h) hd,qualifies,
    show 1 / 8 + (c/(k:ℝ)^2-1/8) = c/(k:ℝ)^2 by ring,
    div_mul_eq_mul_div]
  constructor
  · rintro ⟨⟨y,he⟩,hpos,hb⟩
    have e := on_iff.mpr he
    have hx := D.lift_x e
    have hh := D.H_eq (D.lift_ne e)
    rw [hx] at hh
    exact ⟨D.lift e,fun hz => hpos.ne ((D.zero_height hz).symm.trans hh),hx,
      hh.trans_le hb⟩
  · rintro ⟨P,hp,rfl,hh⟩
    have hn := D.nonzero_of_q hp
    obtain ⟨y,he,-⟩ := D.affine P hn
    rw [← D.H_eq hn]
    exact ⟨⟨y,on_iff.mp he⟩,D.height_positive hd hq hp,hh⟩

end Coordinates
end BeyondBox.TwistProjection
