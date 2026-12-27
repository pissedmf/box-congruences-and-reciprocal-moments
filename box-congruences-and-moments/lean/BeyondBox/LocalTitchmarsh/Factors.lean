module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import BeyondBox.SiftTuples.Factors
public import Mathlib.Tactic.FieldSimp

/-!
# Counting the local obstructions in any positive dimension
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

/-- The remaining coordinate is indexed by none. For k = 1 the type ι is empty. -/
abbrev Roots (ι : Type*) [Fintype ι] {F : Type*} [Field F] (q s : F) :=
  {x : Option ι → F // q * (∏ j, x j) + s = 0}

abbrev Survivors (ι : Type*) [Fintype ι] {F : Type*} [Field F] (q s : F) :=
  {x : Option ι → F // q * (∏ j, x j) + s ≠ 0}

variable {ι F : Type*} [Fintype ι] [Field F] {q s : F}

theorem root_nonzero (hs : s ≠ 0) (x : Roots ι q s) (i : Option ι) : x.val i ≠ 0 := by
  intro h
  have hh := x.prop
  rw [prod_eq_zero (mem_univ i) h, mul_zero, zero_add] at hh
  exact hs hh

/-- Fill in the forced last coordinate by division. -/
def solveLast (q s : F) (u : ι → Fˣ) : Option ι → F
  | none => -s / (q * ∏ i, (u i : F))
  | some i => u i

theorem solution (hq : q ≠ 0) (s : F) (u : ι → Fˣ) :
    q * (∏ j, solveLast q s u j) + s = 0 := by
  have h := mul_ne_zero hq (prod_ne_zero_iff.mpr
    (fun i (_ : i ∈ univ) => (u i).ne_zero))
  rw [Fintype.prod_option]
  change q * (-s / (q * ∏ i, (u i : F)) * ∏ i, (u i : F)) + s = 0
  rw [mul_comm (_ / _), ← mul_assoc, mul_div_cancel₀ _ h, neg_add_cancel]

def rootEquiv (ι : Type*) [Fintype ι] (hq : q ≠ 0) (hs : s ≠ 0) :
    Roots ι q s ≃ (ι → Fˣ) where
  toFun x i := Units.mk0 _ (root_nonzero hs x (some i))
  invFun u := ⟨solveLast q s u, solution hq s u⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    cases i with
    | some j => rfl
    | none =>
      have h : q * (∏ j, x.val (some j)) ≠ 0 :=
        mul_ne_zero hq (prod_ne_zero_iff.mpr fun j _ => root_nonzero hs x (some j))
      change -s / (q * ∏ j, x.val (some j)) = x.val none
      rw [div_eq_iff h]
      have he := (eq_neg_of_add_eq_zero_left x.prop).symm
      rw [Fintype.prod_option, mul_left_comm] at he
      exact he
  right_inv _ := funext fun _ => Units.ext rfl

theorem survivor_shift (hq : q ≠ 0) (x : Option ι → F) :
    q * (∏ j, x j) + 0 ≠ 0 ↔ ∀ i, x i ≠ 0 := by
  simp only [add_zero, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ,
    forall_true_left]
  exact and_iff_right hq

def shiftEquiv (ι : Type*) [Fintype ι] (hq : q ≠ 0) :
    Survivors ι q 0 ≃ (Option ι → Fˣ) where
  toFun x i := Units.mk0 _ ((survivor_shift hq x.val).mp x.prop i)
  invFun u := ⟨fun i => u i, (survivor_shift hq _).mpr fun i => (u i).ne_zero⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ => Units.ext rfl

def modulusEquiv (ι : Type*) [Fintype ι] (hs : s ≠ 0) :
    Survivors ι 0 s ≃ (Option ι → F) where
  toFun x := x.val
  invFun x := ⟨x, by simp [hs]⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

variable (ι) {p : ℕ} [Fact p.Prime]

theorem root_card {q s : ZMod p} (hq : q ≠ 0) (hs : s ≠ 0) :
    Fintype.card (Roots ι q s) = (p - 1) ^ Fintype.card ι := by
  rw [Fintype.card_congr (rootEquiv ι hq hs), Fintype.card_fun, Fintype.card_units, ZMod.card]

theorem survivor_regular_card {q s : ZMod p} (hq : q ≠ 0) (hs : s ≠ 0) :
    Fintype.card (Survivors ι q s) = p ^ (Fintype.card ι + 1) - (p - 1) ^ Fintype.card ι := by
  have he := Fintype.card_subtype_compl (fun x : Option ι → ZMod p => q * (∏ j, x j) + s = 0)
  exact he.trans (by rw [Fintype.card_fun, ZMod.card, Fintype.card_option, root_card ι hq hs])

theorem survivor_shift_card {q : ZMod p} (hq : q ≠ 0) :
    Fintype.card (Survivors ι q 0) = (p - 1) ^ (Fintype.card ι + 1) := by
  rw [Fintype.card_congr (shiftEquiv ι hq), Fintype.card_fun, Fintype.card_units,
    ZMod.card, Fintype.card_option]

theorem survivor_modulus_card {s : ZMod p} (hs : s ≠ 0) :
    Fintype.card (Survivors ι 0 s) = p ^ (Fintype.card ι + 1) := by
  rw [Fintype.card_congr (modulusEquiv ι hs), Fintype.card_fun, ZMod.card, Fintype.card_option]

end BeyondBox.LocalTitchmarsh

end

/-!
# Each normalized surviving proportion is a factor of the singular series
-/

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.SiftTuples

variable (ι : Type*) [Fintype ι] {p : ℕ} [hp : Fact p.Prime]

def residueDensity (q s : ZMod p) :=
  ((Fintype.card (Survivors ι q s) : ℝ) / (p : ℝ)^(Fintype.card ι + 1)) / (1 - 1/(p:ℝ))

theorem density_modulus {s : ZMod p} (hs : s ≠ 0) :
    residueDensity ι 0 s = seriesFactor .modulus p (Fintype.card ι + 1) := by
  have hh : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have he : 1 - 1/(p:ℝ) = (p-1:ℝ)/p := by field_simp
  rw [residueDensity, survivor_modulus_card ι hs, Nat.cast_pow, div_self (by positivity),
    he, one_div, inv_div, seriesFactor, goodWeight]

theorem density_shift {q : ZMod p} (hq : q ≠ 0) :
    residueDensity ι q 0 = seriesFactor .shift p (Fintype.card ι + 1) := by
  have hh : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have he : 1 - 1/(p:ℝ) = (p-1:ℝ)/p := by field_simp
  have hd : (p-1:ℝ)/p ≠ 0 := div_ne_zero (sub_pos.mpr hh).ne' (by positivity)
  rw [residueDensity, survivor_shift_card ι hq, Nat.cast_pow,
    Nat.cast_sub hp.out.one_lt.le, Nat.cast_one, seriesFactor, Nat.add_sub_cancel, he,
    ← div_pow, pow_succ, mul_div_cancel_right₀ _ hd]

theorem density_regular {q s : ZMod p} (hq : q ≠ 0) (hs : s ≠ 0) :
    residueDensity ι q s = seriesFactor .regular p (Fintype.card ι + 1) := by
  have hh : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have he : 1 - 1/(p:ℝ) = (p-1:ℝ)/p := by field_simp
  have hn : (p - 1) ^ Fintype.card ι ≤ p ^ (Fintype.card ι + 1) :=
    (Nat.pow_le_pow_left (Nat.sub_le p 1) _).trans
      (Nat.pow_le_pow_right hp.out.pos (Nat.le_succ _))
  rw [residueDensity, survivor_regular_card ι hq hs, Nat.cast_sub hn, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one, sub_div,
    div_self (by positivity), seriesFactor, Nat.add_sub_cancel, he, div_pow,
    pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Includes all three cases from the labelled-factor theorem. -/
theorem normalized_density (q : ℕ) (s : ℤ) (h : q.Coprime s.natAbs) :
    residueDensity ι (q : ZMod p) s = seriesFactor (kind q s p) p (Fintype.card ι + 1) := by
  by_cases hq : p ∣ q
  · have hs : ¬(p:ℤ) ∣ s := fun hd =>
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp.out, hq, Int.natCast_dvd.mp hd⟩ h
    rw [kind, ite_eq_left hq, (ZMod.natCast_eq_zero_iff _ _).mpr hq]
    exact density_modulus ι (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hs)
  · have hn := mt (ZMod.natCast_eq_zero_iff _ _).mp hq
    rw [kind, ite_eq_right hq]
    split
    next hs =>
      rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hs]
      exact density_shift ι hn
    next hs => exact density_regular ι hn (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hs)

end BeyondBox.LocalTitchmarsh
