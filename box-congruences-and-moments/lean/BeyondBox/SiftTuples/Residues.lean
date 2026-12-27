module

public import BeyondBox.SiftTuples.Brun
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Simultaneous residue restrictions on an integer interval
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

/-- The Chinese remainder bijection for arbitrary excluded sets. -/
theorem pack_classes (T : Finset ℕ) (R : ∀ p, Finset (ZMod p))
    (hp : ∀ p ∈ T, Nat.Prime p) :
    ∃ S : Finset (ZMod (∏ p ∈ T, p)),
      S.card = (∏ p ∈ T, (R p).card) ∧
      ∀ n : ℕ, (n : ZMod (∏ p ∈ T, p)) ∈ S ↔ ∀ p ∈ T, (n : ZMod p) ∈ R p := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact ⟨univ, by rw [card_univ, ZMod.card], fun _ => ⟨fun _ _ h => (notMem_empty _ h).elim, fun _ => mem_univ _⟩⟩
  | @insert p T hpt ih =>
    obtain ⟨hpr, ht⟩ := (forall_mem_insert _ _ _).mp hp
    obtain ⟨S, hc, hs⟩ := ih ht
    have hco : p.Coprime (∏ q ∈ T, q) := Nat.coprime_prod_right_iff.mpr
      fun q hq => (Nat.coprime_primes hpr (ht q hq)).mpr (fun h => hpt (h ▸ hq))
    let e := ZMod.chineseRemainder hco
    rw [prod_insert hpt, prod_insert hpt]
    refine ⟨((R p) ×ˢ S).map e.symm.toEquiv.toEmbedding, ?_, fun n => ?_⟩
    · rw [card_map, card_product, hc]
    rw [mem_map, forall_mem_insert, ← hs]
    constructor
    · rintro ⟨x, hx, h⟩
      change e.symm x = _ at h
      rw [e.symm_apply_eq, map_natCast] at h
      subst x
      exact mem_product.mp hx
    · intro h
      refine ⟨e n, ?_, e.symm_apply_apply _⟩
      rw [map_natCast]
      exact mem_product.mpr h

/-- One complete residue class has a rounding error at most one at an endpoint. -/
theorem residue_range (b m : ℕ) [NeZero m] (r : ZMod m) :
    |(((range b).filter fun n : ℕ => (n : ZMod m) = r).card : ℝ) - b / (m : ℝ)| ≤ 1 := by
  have hm : 0 < m := NeZero.pos _
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  let A := (range b).filter fun n : ℕ => (n : ZMod m) = r
  have h₁ : (range (b / m)).card ≤ A.card := by
    apply card_le_card_of_injOn (fun n => r.val + n * m)
    · intro n hn
      have hx := (Nat.le_div_iff_mul_le hm).mp (mem_range.mp hn : n + 1 ≤ b / m)
      rw [Nat.succ_mul] at hx
      refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
      · exact lt_of_lt_of_le (by simpa only [Nat.add_comm] using Nat.add_lt_add_left r.val_lt (n * m)) hx
      · simp
    · intro x _ y _ h
      exact Nat.eq_of_mul_eq_mul_right hm (Nat.add_left_cancel h)
  have h₂ : A.card ≤ (range (b / m + 1)).card := by
    apply card_le_card_of_injOn (fun n => n / m)
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hn).1).le))
    · intro x hx y hy h
      have hc : x % m = y % m := by
        simpa only [ZMod.val_natCast] using congrArg ZMod.val
          ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      change x / m = y / m at h
      exact (Nat.mod_add_div x m).symm.trans <| by rw [hc, h, Nat.mod_add_div]
  rw [card_range] at h₁ h₂
  have hlo : ((b / m : ℕ) : ℝ) ≤ b / (m : ℝ) := by
    rw [le_div_iff₀ hmr]
    exact_mod_cast Nat.div_mul_le_self b m
  have hhi : (b : ℝ) / m < ((b / m : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hmr, add_mul, one_mul]
    exact_mod_cast Nat.lt_div_mul_add hm
  rw [abs_le]
  have hh₁ : ((b / m : ℕ) : ℝ) ≤ A.card := by exact_mod_cast h₁
  have hh₂ : (A.card : ℝ) ≤ ((b / m : ℕ) : ℝ) + 1 := by exact_mod_cast h₂
  constructor <;> linarith

/-- The interval may have any length, including zero. -/
theorem residue_interval {a b : ℕ} (hab : a ≤ b) (m : ℕ) [NeZero m] (r : ZMod m) :
    |(((Ico a b).filter fun n : ℕ => (n : ZMod m) = r).card : ℝ) -
      (b - (a : ℝ)) / m| ≤ 2 := by
  have ha := residue_range a m r
  have hb := residue_range b m r
  have h : (((range b).filter fun n : ℕ => (n : ZMod m) = r).card : ℝ) =
      (((range a).filter fun n : ℕ => (n : ZMod m) = r).card : ℝ) +
      (((Ico a b).filter fun n : ℕ => (n : ZMod m) = r).card : ℝ) := by
    rw [range_eq_Ico, range_eq_Ico, ← Ico_union_Ico_eq_Ico (Nat.zero_le a) hab,
      filter_union, card_union_of_disjoint, Nat.cast_add]
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _)
      (Ico_disjoint_Ico_consecutive 0 a b)
  rw [h, abs_le] at hb
  rw [abs_le] at ha
  rw [sub_div, abs_le]
  constructor <;> linarith

/-- A union of `S.card` classes has error at most twice that number. -/
theorem residues_interval {a b : ℕ} (hab : a ≤ b) (m : ℕ) [NeZero m] (S : Finset (ZMod m)) :
    |(((Ico a b).filter fun n : ℕ => (n : ZMod m) ∈ S).card : ℝ) -
      (b - (a : ℝ)) * (S.card / (m : ℝ))| ≤ 2 * S.card := by
  let A := (Ico a b).filter fun n : ℕ => (n : ZMod m) ∈ S
  have h : A.card = ∑ r ∈ S, ((Ico a b).filter fun n : ℕ => (n : ZMod m) = r).card := by
    rw [card_eq_sum_card_fiberwise (f := fun n : ℕ => (n : ZMod m)) (t := S)
      (fun _ hn => (mem_filter.mp hn).2 : Set.MapsTo (fun n : ℕ => (n : ZMod m)) (A : Set ℕ) ↑S)]
    refine sum_congr rfl fun r hr => congrArg card ?_
    ext n
    simp only [A, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hr⟩, h.2⟩⟩
  rw [h, Nat.cast_sum]
  have he : (b - (a : ℝ)) * (S.card / (m : ℝ)) = ∑ _r ∈ S, (b - (a : ℝ)) / m := by
    rw [sum_const, nsmul_eq_mul]
    ring
  rw [he, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans <|
    (sum_le_sum (fun r _ => residue_interval hab m r)).trans_eq <| by
      rw [sum_const, nsmul_eq_mul, mul_comm]

end BeyondBox.SiftTuples
