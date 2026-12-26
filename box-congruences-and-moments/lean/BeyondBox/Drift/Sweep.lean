module

public import BeyondBox.Drift.Samples

/-!
# Counting integer multiples in translated intervals by a telescoping sum
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Arc Endpoint Hyperbola
open Size hiding row
open scoped Topology

namespace Drift

variable {a h k : ℤ} {q d i j m n u v J : ℕ}
  {A B C L T X Y Z t z x y : ℝ}

variable {s : ℝ}

def phi (d : ℕ) (t L : ℝ) : ℝ := ⌈(t+L)/d⌉ - (⌈t/d⌉:ℤ)

theorem phi_card (d : ℕ) (t : ℝ) (hl : 0 ≤ L) :
    phi d t L = (integers (t/d) ((t+L)/d)).card := by
  have hi : ⌈t/d⌉ ≤ ⌈(t+L)/d⌉ := Int.ceil_mono
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right hl) (Nat.cast_nonneg d))
  rw [integers,Int.card_Ico,← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hi),
    Int.cast_sub,phi]

theorem phi_error (d : ℕ) (t L : ℝ) :
    |phi d t L - L/d| ≤ 1 := by
  rw [phi,add_div,abs_le]
  constructor <;> linarith [Int.le_ceil (t/d),Int.ceil_lt_add_one (t/d),
    Int.le_ceil (t/d+L/d),Int.ceil_lt_add_one (t/d+L/d)]

theorem phi_add (d : ℕ) (t L s : ℝ) :
    phi d t (L+s) = phi d t L + phi d (t+L) s := by
  unfold phi
  rw [← add_assoc]
  ring

def sweep (J d : ℕ) (s t L : ℝ) := ∑ j ∈ segmentN J, phi d (t-s*j) L

theorem sweep_mono (J d : ℕ) (s t : ℝ) : Monotone (sweep J d s t) := by
  intro A B h
  apply sum_le_sum
  intro j _
  unfold phi
  refine sub_le_sub ?_ le_rfl
  exact Int.cast_le.mpr (Int.ceil_mono
    (div_le_div_of_nonneg_right (by gcongr) (Nat.cast_nonneg _)))

theorem telescope (J d : ℕ) (s t : ℝ) :
    sweep J d s t s = phi d (t-s*J) (s*J) := by
  induction J with
  | zero => simp [sweep,segmentN,phi]
  | succ J ih =>
    rw [sweep,segmentN,sum_Icc_succ_top (by omega),← segmentN,← sweep,ih,Nat.cast_succ]
    unfold phi
    rw [show t-s*((J:ℝ)+1)+s=t-s*J by ring,sub_add_cancel,sub_add_cancel]
    ring

theorem blocks (J d : ℕ) (s t : ℝ) (n : ℕ) :
    |sweep J d s t (n*s) - J*(n*s/d)| ≤ n := by
  induction n with
  | zero => simp [sweep,phi]
  | succ n ih =>
    have he : sweep J d s t ((n+1)*s) = sweep J d s t (n*s) + sweep J d s (t+n*s) s := by
      rw [sweep,sweep,sweep,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [add_mul,one_mul,phi_add,show t-s*j+n*s=t+n*s-s*j by ring]
    rw [Nat.cast_succ,he,telescope,abs_le]
    have hi := abs_le.mp (phi_error d (t+n*s-s*J) (s*J))
    rw [abs_le] at ih
    simp only [div_eq_mul_inv] at hi ih ⊢
    constructor <;> linarith only [hi,ih]

end Drift

end BeyondBox.Pairs
