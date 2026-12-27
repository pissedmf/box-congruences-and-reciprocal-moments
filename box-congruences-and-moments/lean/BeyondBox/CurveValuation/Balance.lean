module

public import BeyondBox.CurveValuation.Split

@[expose] public section

noncomputable section

section

/-!
# The signed change and the cost of each polynomial on a selected disc
-/

open Polynomial Finset BeyondBox.Discs
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F : Type} [Field F] [IsAlgClosed F] {D : Value F} {s : ℝ}

namespace Point

variable (x y : Point D) {r : ℝ}

omit [IsAlgClosed F] in
theorem overlap_nn (hr : 0 ≤ r) : 0 ≤ x.overlap y r := by
  unfold overlap
  split
  · exact (D.order.nn _ _ hr).1
  exact le_rfl

def budget (r : ℝ) (p : F[X]) :=
  ∑ i : Atom p, (x.overlap (ofField D (root p i)) r + x.loss r)

omit [IsAlgClosed F] in
theorem budget_nn (hr : 0 ≤ r) (p : F[X]) : 0 ≤ x.budget r p :=
  sum_nonneg fun _ _ => add_nonneg (x.overlap_nn _ hr) (x.overlap_nn _ hr)

theorem absolute_change {P : Poly D} (hp : x.System r P) (hr : 0 ≤ r) (p : F[X]) :
    |P.v p - (D.gauss 0).v p| ≤ x.budget r p := by
  rw [discrepancy hp]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have ha := x.overlap_nn (ofField D (root p i)) hr
  have hb : 0 ≤ x.loss r := x.overlap_nn _ hr
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [IsAlgClosed F] in
theorem variable_order {P : Poly D} (hp : x.System r P) :
    P.v X = x.overlap (ofField D 0) r - x.loss r := by
  simpa only [map_zero,sub_zero,D.zero,min_self,zero_add] using hp 0

omit [IsAlgClosed F] in
theorem variable_loss {P : Poly D} (hp : x.System r P) (hr : 0 ≤ r) :
    max 0 (-P.v X) = x.loss r := by
  rw [x.variable_order hp]
  cases h : x.side with
  | false =>
    have hz : x.loss r = 0 := by simp [loss,overlap,h,infinity]
    rw [hz,sub_zero,max_eq_left (neg_nonpos.mpr (x.overlap_nn _ hr))]
  | true =>
    have hz : x.overlap (ofField D 0) r = 0 := by simp [overlap,h,side_zero]
    rw [hz,zero_sub,neg_neg,max_eq_right (show 0 ≤ x.loss r from x.overlap_nn _ hr)]

end Point

namespace Marking

variable (M : Marking F) {hs : 0 < s} (d : (M.marks D hs).Disc)

abbrev center : Point D := M.position D d.i

omit [IsAlgClosed F] in
theorem integrated (f : M.Label → ℝ) :
    (∑ i, f i * (M.marks D hs).D.atDepth d.i i d.depth) * s =
      ∑ i, f i * (M.center d).overlap (M.position D i) (d.depth*s) := by
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc]
  exact congrArg (f i * ·) ((congrArg (· * s) (M.depth D hs d.i i d.depth)).trans
    (div_mul_cancel₀ _ hs.ne'))

theorem change (P : Poly D) (h : (M.center d).System (d.depth*s) P) :
    d.change * s = ∑ j, M.a j * (P.v (M.p j) - (D.gauss 0).v (M.p j)) := by
  change (∑ i : M.Label, M.signed i * (M.marks D hs).D.atDepth d.i i d.depth) * s = _
  rw [M.integrated d M.signed]
  rw [Fintype.sum_sum_type]
  simp only [signed,zero_mul,sum_const_zero,zero_add,Fintype.sum_sigma,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Point.discrepancy h,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool,position,Bool.false_eq_true,↓reduceIte,
    Point.loss,center]
  ring

omit [IsAlgClosed F] in
theorem cost :
    d.cost * s = (M.center d).overlap (Point.ofField D 0) (d.depth*s) +
      (M.center d).loss (d.depth*s) + ∑ j, M.w j * (M.center d).budget (d.depth*s) (M.p j) := by
  change (∑ i : M.Label, M.weight i * (M.marks D hs).D.atDepth d.i i d.depth) * s = _
  rw [M.integrated d M.weight]
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  congr 1
  · simp [weight,position,center,Point.loss,add_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type,Point.budget,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool,weight,position,Bool.false_eq_true,↓reduceIte,
    Point.loss,center]
  ring

omit [IsAlgClosed F] in
theorem loss : d.loss * s = (M.center d).loss (d.depth*s) := by
  change (M.marks D hs).D.atDepth d.i (.inl true) d.depth * s = _
  rw [M.depth,div_mul_cancel₀ _ hs.ne']
  rfl

end Marking

end BeyondBox.CurveValuation

end

section

/-!
# Order models for every bounded-cost disc, including the zero direction
-/

open Polynomial Finset BeyondBox.Discs
open scoped Classical

namespace BeyondBox.CurveValuation

namespace Marking

variable {F : Type} [Field F] [IsAlgClosed F] {D : Value F} {s : ℝ}
    (M : Marking F) {hs : 0 < s} (d : (M.marks D hs).Disc)

theorem estimate (P : Poly D) (h : (M.center d).System (d.depth*s) P) :
    |P.v X| ≤ d.cost*s ∧ max 0 (-P.v X) = d.loss*s ∧
    ∀ j, M.w j * |P.v (M.p j) - (D.gauss 0).v (M.p j)| ≤ d.cost*s := by
  have hr := mul_nonneg d.nn hs.le
  have ho := (M.center d).overlap_nn (Point.ofField D 0) hr
  have hl : 0 ≤ (M.center d).loss (d.depth*s) := (M.center d).overlap_nn _ hr
  have hp (j : M.J) (_ : j ∈ univ) :
      0 ≤ M.w j * (M.center d).budget (d.depth*s) (M.p j) :=
    mul_nonneg (M.pos j).le ((M.center d).budget_nn hr _)
  rw [M.cost,M.loss]
  refine ⟨?_,(M.center d).variable_loss h hr,?_⟩
  · rw [(M.center d).variable_order h]
    refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg hp))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro j
  exact le_trans (mul_le_mul_of_nonneg_left ((M.center d).absolute_change h hr _)
    (M.pos j).le) ((single_le_sum hp (mem_univ j)).trans
      (le_add_of_nonneg_left (add_nonneg ho hl)))

omit [IsAlgClosed F] in
theorem zero_branch (hs : 0 < s) :
    (M.position D (.inl false)).System (1*s) (D.gauss s) := by
  have h := (Point.ofField D 0).finite_side (Point.side_zero D) hs.le
  have hz : (Point.ofField D 0).z = 0 := by simp [Point.ofField,D.zero]
  rw [one_mul]
  intro a
  have he := h a
  change (D.gauss s).v (taylor ((Point.ofField D 0).z) (X-C a)) = _ at he
  rw [hz,taylor_zero] at he
  exact he

theorem zero_change (hs : 0 < s) :
    (M.marks D hs).value * s =
      ∑ j, M.a j * ((D.gauss s).v (M.p j) - (D.gauss 0).v (M.p j)) := by
  let e : (M.marks D hs).Disc := ⟨.inl false,1,zero_le_one⟩
  exact M.change e (D.gauss s) (M.zero_branch hs)

theorem all_discs :
    ∃ P : Poly D, |P.v X| ≤ d.cost*s ∧ max 0 (-P.v X) = d.loss*s ∧
      (∀ j, M.w j * |P.v (M.p j) - (D.gauss 0).v (M.p j)| ≤ d.cost*s) ∧
      d.change * s = ∑ j, M.a j * (P.v (M.p j) - (D.gauss 0).v (M.p j)) := by
  obtain ⟨P,h⟩ := (M.center d).exists_system (mul_nonneg d.nn hs.le)
  obtain ⟨h₁,h₂,h₃⟩ := M.estimate d P h
  exact ⟨P,h₁,h₂,h₃,M.change d P h⟩

end Marking

end BeyondBox.CurveValuation

end
