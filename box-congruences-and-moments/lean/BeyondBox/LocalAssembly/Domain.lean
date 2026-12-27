module

public import BeyondBox.LocalTitchmarsh.Sizes
public import BeyondBox.MarkedComparison.Endpoint

/-!
# One Cartesian domain for the matched searches and the arithmetic model
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly

open BeyondBox.LocalTitchmarsh Real

variable {ι : Type*} {Q : ℕ} {I : ι → Segment}

def axes (Q : ℕ) (I : ι → Segment) (j : Option ι) : Finset ℕ :=
  match j with
  | none => Ico Q (2 * Q)
  | some i => Ioc (lower I i) (upper I i)

def left (Q : ℕ) (I : ι → Segment) : Option ι → ℕ
  | none => Q - 1
  | some i => lower I i

def right (Q : ℕ) (I : ι → Segment) : Option ι → ℕ
  | none => 2 * Q - 1
  | some i => upper I i

def base (Q : ℕ) (M : ι → ℝ) : Option ι → ℝ
  | none => Q
  | some i => M i

theorem left_le_right (Q : ℕ) (I : ι → Segment) (j : Option ι) :
    left Q I j ≤ right Q I j := by
  cases j with
  | none => simp only [left, right]; omega
  | some i => exact (I i).start_le_stop

theorem axes_eq (hQ : 0 < Q) (I : ι → Segment) (j : Option ι) :
    axes Q I j = Ioc (left Q I j) (right Q I j) := by
  cases j with
  | none =>
    ext n
    simp only [axes, left, right, mem_Ico, mem_Ioc]
    omega
  | some i => rfl

theorem axes_positive (hQ : 0 < Q) (i : Option ι) (n : ℕ) (h : n ∈ axes Q I i) :
    0 < n := by
  rw [axes_eq hQ] at h
  exact (Nat.zero_le _).trans_lt (mem_Ioc.mp h).1

variable [Fintype ι] {M α : ι → ℝ} {D : ℝ}

theorem axes_domain (Q : ℕ) (I : ι → Segment) :
    Fintype.piFinset (axes Q I) = ambient Q I := rfl

theorem base_product (Q : ℕ) (M : ι → ℝ) :
    ∏ j, base Q M j = scale Q M := Fintype.prod_option _

theorem base_positive (h : Sizes Q M α I D) (j : Option ι) : 0 < base Q M j := by
  cases j with
  | none => exact Nat.cast_pos.mpr h.modulus
  | some i => exact h.positive i

theorem base_lower (h : Sizes Q M α I D) (j : Option ι) :
    base Q M j ≤ (left Q I j : ℝ) + 1 := by
  cases j with
  | none =>
    simp only [base, left, Nat.cast_sub (show 1 ≤ Q from h.modulus), Nat.cast_one]
    linarith
  | some i => exact (h.left i).trans (cutIndex_bounds _ (I i).pos).2

theorem base_upper (h : Sizes Q M α I D) (j : Option ι) :
    (right Q I j : ℝ) ≤ 2 * base Q M j := by
  cases j with
  | none =>
    change (↑(2 * Q - 1 : ℕ) : ℝ) ≤ 2 * Q
    exact_mod_cast Nat.sub_le (2 * Q) 1
  | some i =>
    have ha := (cutIndex_bounds (!(I i).leftOpen) (I i).pos).1
    have hb := (cutIndex_bounds (I i).rightOpen ((I i).pos.trans_le (I i).ordered)).1
    simp only [right, upper, Segment.stop, Segment.start, Nat.cast_max, base]
    exact max_le (ha.trans ((I i).ordered.trans (h.right i))) (hb.trans (h.right i))

theorem ceiling_product (h : Sizes Q M α I D) :
    ((∏ i, right Q I i : ℕ) : ℝ) ≤ 2 ^ (Fintype.card ι + 1) * scale Q M := by
  rw [Nat.cast_prod]
  refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => base_upper h j)).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_option, base_product]

end BeyondBox.LocalAssembly
