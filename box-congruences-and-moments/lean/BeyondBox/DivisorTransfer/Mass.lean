module

public import BeyondBox.DivisorTransfer.Kernel
public import BeyondBox.HyperTranslate.Boxes

/-!
# Total variation from the two-factor box estimate
-/

@[expose] public section

noncomputable section

open Finset Real BeyondBox.HyperCompletion BeyondBox.Pairs.Size
open scoped Classical

namespace BeyondBox.DivisorTransfer

variable {q : ℕ} [NeZero q] {a x y : ZMod q}
variable {r i j d e n k u v m X Y N : ℕ} {B D L K H Z ρ : ℝ}

/-- Majorant for the variation on a full rectangle, valid also for its subsets. -/
def Variation (f : ZMod q → ℝ) (B : ℝ) : Prop :=
  ∀ x y : ZMod q, ∀ X Y : ℕ,
    rect (fun z => |f z|) x y X Y ≤ B*(1+(X:ℝ)*Y/q)

omit [NeZero q] in
theorem abs_rect (f : ZMod q → ℝ) (x y : ZMod q) (X Y : ℕ) :
    |rect f x y X Y| ≤ rect (fun z => |f z|) x y X Y :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)

omit [NeZero q] in
theorem Variation.bound {f : ZMod q → ℝ} (h : Variation f B)
    (x y : ZMod q) (X Y : ℕ) : |rect f x y X Y| ≤ B*(1+(X:ℝ)*Y/q) :=
  (abs_rect _ _ _ _ _).trans (h x y X Y)

omit [NeZero q] in
theorem shift_segment (x : ZMod q) (X : ℕ) (f : ZMod q → ℝ) :
    (∑ i ∈ range X, f (x+i)) = ∑ i ∈ segmentN X, f (x-1+i) := by
  rw [segmentN, ← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [Order.succ_eq_add_one, add_tsub_cancel_right, Nat.cast_add, Nat.cast_one,
    ← add_assoc,sub_add_cancel]

omit [NeZero q] in
theorem hits (a x y : ZMod q) (X Y : ℕ) :
    rect (fun z => if z = a then 1 else 0) x y X Y =
      ((HyperTranslate.pairs a (x-1) (y-1) X Y).card:ℝ) := by
  unfold rect HyperTranslate.pairs
  rw [shift_segment x X (fun z => ∑ j ∈ range Y,
      if z*(y+(j:ZMod q)) = a then (1:ℝ) else 0), ← sum_boole, sum_product]
  refine sum_congr rfl fun i _ => ?_
  exact shift_segment y Y (fun z => if (x-1+(i:ZMod q))*z = a then 1 else 0)

theorem inverse_totient (q : ℕ) [NeZero q] :
    1 / (q.totient:ℝ) ≤ (q.divisors.card:ℝ) / q := by
  have hq := NeZero.pos q
  have ht := Nat.totient_pos.mpr hq
  have h : q ≤ q.divisors.card * q.totient := calc
    _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _ ∈ q.divisors, q.totient :=
      sum_le_sum fun _ hd => Nat.le_of_dvd ht (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
    _ = _ := by simp
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast h

variable {F : ℕ → ℝ}

theorem box_variation (hf : Subpower F) (hb : BoxBound F) (hq : 1 < q) (ha : IsUnit a) :
    Variation (weight a) (2*F q + q.divisors.card) := by
  intro x y X Y
  have step (z : ZMod q) :
      |weight a z| ≤ (if z = a then (1:ℝ) else 0) + (q.divisors.card:ℝ)/q := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · split <;> norm_num
    · split
      · rw [abs_of_nonneg (by positivity)]
        exact inverse_totient q
      · rw [zero_div,abs_zero]
        positivity
  calc
    _ ≤ rect (fun z => if z = a then 1 else 0) x y X Y +
        (X:ℝ)*Y*((q.divisors.card:ℝ)/q) := by
      refine le_trans (b:=rect (fun z => (if z = a then 1 else 0) +
        (q.divisors.card:ℝ)/q) x y X Y)
        (sum_le_sum fun _ _ => sum_le_sum fun _ _ => step _) ?_
      simp only [rect,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [hits]
      have h := HyperTranslate.box_any hf hb hq (x-1) (y-1) ha X Y
      rw [add_mul]
      refine add_le_add h ?_
      rw [mul_add, mul_one]
      exact le_trans (le_of_eq (by ring : (X:ℝ)*Y*((q.divisors.card:ℝ)/q) =
        (q.divisors.card:ℝ)*((X:ℝ)*Y/q))) (le_add_of_nonneg_left (by positivity))

end BeyondBox.DivisorTransfer
