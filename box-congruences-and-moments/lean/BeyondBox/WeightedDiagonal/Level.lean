module

public import BeyondBox.WeightedDiagonal.Arithmetic
public import BeyondBox.WeightedDiagonal.PrimeCells
public import BeyondBox.WeightedDiagonal.Strip
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.IntervalCases

/-!
# Congruence levels, admissible primes and the Chinese remainder theorem
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open Icosahedron SquareAlgebra
namespace Rational

/-- A finite localization. Extra primes can be included for the
arithmetic model if the fixed residue makes R a unit there. -/
structure Level (a : ℕ) where
  m : ℕ
  pos : 0 < m
  divisible : 60 ∣ m
  d : ℕ
  u : ℕ
  v : ℕ
  fixed : Congruences a d u v
  unitD : Nat.Coprime m d
  unit : Nat.Coprime m (branch d u v)

def levelOne : Level 1 where
  m := 60
  pos := by decide
  divisible := dvd_refl _
  d := 7
  u := 7
  v := 343
  fixed := by constructor <;> decide
  unitD := by decide
  unit := by decide

def levelThree : Level 3 where
  m := 60
  pos := by decide
  divisible := dvd_refl _
  d := 1
  u := 1
  v := 1
  fixed := by constructor <;> decide
  unitD := by decide
  unit := by decide

abbrev Place (M : ℕ) := {p : ℕ // p.Prime ∧ ¬p ∣ M}

variable {M a : ℕ}

scoped instance placePrime (i : Place M) : Fact i.val.Prime := ⟨i.property.1⟩

theorem above_five (h : 60 ∣ M) (i : Place M) : 5 < i.val := by
  obtain ⟨p,hp,hp'⟩ := i
  change 5 < p
  have hp2 : 2 ≤ p := hp.two_le
  by_contra! hl
  apply hp'
  refine dvd_trans ?_ h
  interval_cases p <;> decide

theorem norm_series (M : ℕ) : Summable (fun i : Place M => 1 / (i.val : ℝ)^2) :=
  (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective Subtype.val_injective

def cutoff (M : ℕ) (H : ℝ) : Finset (Place M) :=
  (Icc 1 ⌊H^((1:ℝ)/8)⌋₊).subtype _

theorem mem_cutoff (H : ℝ) (i : Place M) :
    i ∈ cutoff M H ↔ (i.val : ℝ) ≤ H^((1:ℝ)/8) := by
  rw [cutoff,mem_subtype,mem_Icc, and_iff_right i.property.1.one_le]
  exact Nat.le_floor_iff' i.property.1.ne_zero

def joint (T : Finset (Place M)) : ℕ := M * ∏ i ∈ T, i.val^2

theorem joint_pos (hm : 0 < M) (T : Finset (Place M)) : 0 < joint T :=
  Nat.mul_pos hm (prod_pos fun i _ => pow_pos i.property.1.pos _)

theorem coordinate_crt (T : Finset (Place M)) (r : ℕ)
    (u : ∀ i : T, ZMod (i.val.val^2)) :
    ∃ a : ℤ, ∀ z : ℤ, z ≡ a [ZMOD joint T] →
      z ≡ r [ZMOD M] ∧ ∀ i : T, (z : ZMod (i.val.val^2)) = u i := by
  let x (i : Place M) := if h : i ∈ T then (u ⟨i,h⟩).val else 0
  let q (i : Place M) := i.val^2
  have hpair : Set.Pairwise (T : Set (Place M)) (fun i j => (q i).Coprime (q j)) :=
    fun i _ j _ h => ((Nat.coprime_primes i.property.1 j.property.1).mpr
      (fun he => h (Subtype.ext he))).pow _ _
  obtain ⟨y,hy⟩ := Nat.chineseRemainderOfFinset x q T
    (fun i _ => pow_ne_zero _ i.property.1.ne_zero) hpair
  have hcop : M.Coprime (∏ i ∈ T, q i) := Nat.coprime_prod_right_iff.mpr fun i _ =>
    (i.property.1.coprime_iff_not_dvd.mpr i.property.2).symm.pow_right _
  obtain ⟨b,hb,hy'⟩ := Nat.chineseRemainder hcop r y
  refine ⟨b,fun z hz => ⟨?_,?_⟩⟩
  · have hd : M ∣ joint T := dvd_mul_right _ _
    exact (hz.of_dvd (by exact_mod_cast hd)).trans (Int.natCast_modEq_iff.mpr hb)
  · rintro ⟨i,hi⟩
    have hd : q i ∣ ∏ j ∈ T, q j := dvd_prod_of_mem q hi
    have hm : q i ∣ joint T := dvd_mul_of_dvd_right hd M
    have he : z ≡ (x i : ℤ) [ZMOD q i] := (hz.of_dvd (by exact_mod_cast hm)).trans
      (Int.natCast_modEq_iff.mpr ((hy'.of_dvd hd).trans (hy i hi)))
    have hc := (ZMod.intCast_eq_intCast_iff z (x i) (q i)).mpr he
    simpa only [x,dite_eq_left hi,Int.cast_natCast,ZMod.natCast_zmod_val] using hc

end Rational

end BeyondBox.WeightedDiagonal
