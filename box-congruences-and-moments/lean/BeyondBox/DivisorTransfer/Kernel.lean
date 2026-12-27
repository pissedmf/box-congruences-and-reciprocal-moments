module

public import BeyondBox.HyperCompletion.Mean
public import BeyondBox.HyperCompletion.Loss

/-!
# Unit-adjusted product discrepancies and exact periodic cancellation
-/

@[expose] public section

noncomputable section

open Finset Real BeyondBox.HyperCompletion BeyondBox.Pairs.Size
open scoped Classical

namespace BeyondBox.DivisorTransfer

variable {q : ℕ} [NeZero q] {a x y : ZMod q}
variable {r i j d e n k u v m X Y N : ℕ} {B D L K H Z ρ : ℝ}

/-- The centered weight of a product residue. -/
def weight (a z : ZMod q) : ℝ :=
  (if z = a then 1 else 0) - (if IsUnit z then 1 else 0) / q.totient

def rect (f : ZMod q → ℝ) (x y : ZMod q) (X Y : ℕ) : ℝ :=
  ∑ i ∈ range X, ∑ j ∈ range Y, f ((x+i)*(y+j))

omit [NeZero q] in
theorem rect_swap (f : ZMod q → ℝ) (x y : ZMod q) (X Y : ℕ) :
    rect f x y X Y = rect f y x Y X := by
  unfold rect
  rw [sum_comm]
  simp_rw [mul_comm (x + _)]

omit [NeZero q] in
theorem rect_add (f : ZMod q → ℝ) (x y : ZMod q) (u v Y : ℕ) :
    rect f x y (u+v) Y = rect f x y u Y + rect f (x+u) y v Y := by
  simp only [rect, sum_range_add, Nat.cast_add, add_assoc]

omit [NeZero q] in
theorem rect_add_right (f : ZMod q → ℝ) (x y : ZMod q) (u v X : ℕ) :
    rect f x y X (u+v) = rect f x y X u + rect f x (y+u) X v := by
  rw [rect_swap, rect_add, rect_swap f y, rect_swap f (y+u)]

theorem units_card (q : ℕ) [NeZero q] :
    #{z : ZMod q | IsUnit z} = q.totient := by
  rw [← ZMod.card_units_eq_totient, ← card_univ]
  symm
  refine card_bij (fun u _ => (u : ZMod q)) (fun u _ =>
    mem_filter.mpr ⟨mem_univ _,u.isUnit⟩) (fun _ _ _ _ h => Units.ext h) ?_
  intro z hz
  exact ⟨(mem_filter.mp hz).2.unit,mem_univ _,rfl⟩

theorem weight_sum (a : ZMod q) : ∑ z : ZMod q, weight a z = 0 := by
  have ht : (q.totient:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp only [weight, sum_sub_distrib, ← sum_div, sum_boole (fun z : ZMod q => IsUnit z), units_card]
  simp [ht]

theorem sum_multiply (ha : IsUnit a) (y : ZMod q) :
    ∑ z : ZMod q, weight a (z*y) = 0 := by
  by_cases h : IsUnit y
  · rw [← weight_sum a]
    exact Fintype.sum_equiv h.unit.mulRight _ _ fun _ => rfl
  · refine sum_eq_zero fun z _ => ?_
    have hn : ¬ IsUnit (z*y) := fun e => h (IsUnit.mul_iff.mp e).2
    have hn' : z*y ≠ a := fun e => hn (e.symm ▸ ha)
    simp [weight,hn,hn']

theorem period (ha : IsUnit a) (x y : ZMod q) (Y : ℕ) :
    rect (weight a) x y q Y = 0 := by
  unfold rect
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  rw [← sum_residues (fun z : ZMod q => weight a ((x+z)*(y+(j:ZMod q)))),
    ← sum_multiply ha (y+(j:ZMod q))]
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)

theorem strip_periods (ha : IsUnit a) (x y : ZMod q) (X Y : ℕ) :
    rect (weight a) x y X Y = rect (weight a) x y (X%q) Y := by
  by_cases h : X < q
  · rw [Nat.mod_eq_of_lt h]
  have hq := NeZero.pos q
  have hx : q ≤ X := by omega
  calc
    _ = rect (weight a) x y (q+(X-q)) Y := by rw [Nat.add_sub_of_le hx]
    _ = rect (weight a) x y (X-q) Y := by
      rw [rect_add,period ha,ZMod.natCast_self,add_zero,zero_add]
    _ = _ := by rw [strip_periods ha x y (X-q) Y, ← Nat.mod_eq_sub_mod hx]
termination_by X
decreasing_by omega

theorem short_rect (ha : IsUnit a) (x y : ZMod q) (X Y : ℕ) :
    rect (weight a) x y X Y = rect (weight a) x y (X%q) (Y%q) := by
  rw [strip_periods ha, rect_swap, strip_periods ha y,rect_swap]

end BeyondBox.DivisorTransfer
