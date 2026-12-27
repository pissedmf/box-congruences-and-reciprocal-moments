module

public import BeyondBox.GranvilleTwists.IntegralGroup
public import BeyondBox.GranvilleTwists.Cover
public import BeyondBox.GranvilleTwists.Cutoff
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Integral collision bound from the plane curve inputs
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.GranvilleTwists

variable {f : ℤ[X]}

abbrev IPair (f : ℤ[X]) := IArg f × IArg f

def planeEq (f : ℤ[X]) (m l : ℕ) (z : IPair f) : Prop :=
  (l:ℤ)^2 * iValue f z.1 = (m:ℤ)^2 * iValue f z.2

/-- Data supplied by decomposing the plane curve into absolutely
irreducible components, using Bézout for the non-rational components
and putting lines without two integer points in the residual set.
`locus i` is the integral locus of a curved component. -/
structure PlanePieces (f : ℤ[X]) where
  Index : Type
  locus : Index → IPair f → Prop
  degree : Index → ℕ
  range : ∀ i, 2 ≤ degree i ∧ degree i ≤ f.natDegree
  split : ∀ m l : ℕ, 0 < m → 0 < l →
    ∃ (B : Finset (IPair f)) (I : Finset Index), B.card ≤ f.natDegree^2 + f.natDegree ∧
      I.card ≤ f.natDegree ∧ ∀ z, planeEq f m l z →
        OnLine f m l z.1.val z.2.val ∨ z ∈ B ∨ ∃ i ∈ I, locus i z

/-- Bombieri--Pila, Theorem 5, in its uniform consequence for curved
components of bounded degree. -/
def BombieriPila (F : PlanePieces f) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (i : F.Index) (P : ℝ), 1 ≤ P → ∀ S : Finset (IPair f),
    (∀ z ∈ S, F.locus i z ∧ iHeight z.1 ≤ P ∧ iHeight z.2 ≤ P) →
      (S.card : ℝ) ≤ C * P ^ (3/4:ℝ)

def levels (z : IPair f) : ℕ × ℕ :=
  (squarePart (iValue f z.1), squarePart (iValue f z.2))

def atLevel (w : ℕ × ℕ) (z : IPair f) := levels z = w

theorem plane_eq_of_collision {z : IPair f} (hz : (integralFamily f).collision z) :
    planeEq f (levels z).1 (levels z).2 z := by
  have h : kernel (iValue f z.1) = kernel (iValue f z.2) := hz.1
  unfold planeEq
  change _ * iValue f z.1 = _ * iValue f z.2
  rw [decomp (iValue f z.1), decomp (iValue f z.2)]
  simp only [levels, h]
  ring

/-- The exceptional intersections and the curved components have a
uniform bound, while the line contribution vanishes. -/
theorem fixed_levels (hf : 1 < (complexForm f).roots.toFinset.card)
    (F : PlanePieces f) (bp : BombieriPila F) :
    ∃ C : ℝ, 0 < C ∧ ∀ m l : ℕ, 0 < m → 0 < l → ∀ P : ℝ, 1 ≤ P →
      ∀ S : Finset (IPair f), (∀ z ∈ S, levels z = (m,l) ∧
        (integralFamily f).collision z ∧ iHeight z.1 ≤ P ∧ iHeight z.2 ≤ P) →
        (S.card : ℝ) ≤ C * P ^ (3/4:ℝ) := by
  obtain ⟨C, hC, hbp⟩ := bp
  let d : ℝ := f.natDegree
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨d^2 + d + 1 + d*C, by positivity, ?_⟩
  intro m l hm hl P hP S hS
  obtain ⟨B, I, hB, hI, h⟩ := F.split m l hm hl
  have hc : (S.card : ℝ) ≤ B.card + I.card * (C * P ^ (3/4:ℝ)) := by
    refine card_cover_exception _ B I F.locus ?_ ?_
    · intro z hz
      obtain ⟨he, hcol, -⟩ := hS z hz
      have hp := plane_eq_of_collision hcol
      rw [he] at hp
      exact (h z hp).resolve_left (no_line hf hcol hm)
    · intro i _
      refine hbp i P hP _ ?_
      intro z hz
      obtain ⟨hs, hlocus⟩ := mem_filter.mp hz
      exact ⟨hlocus, (hS z hs).2.2⟩
  have hb : (B.card : ℝ) ≤ d^2 + d := by unfold d; exact_mod_cast hB
  have hi : (I.card : ℝ) ≤ d := by unfold d; exact_mod_cast hI
  have hp : 1 ≤ P ^ (3/4:ℝ) := Real.one_le_rpow hP (by norm_num)
  have hp' : 0 < P := zero_lt_one.trans_le hP
  calc
    _ ≤ _ := hc
    _ ≤ (d^2+d+1)*P^(3/4:ℝ) + d * (C * P ^ (3/4:ℝ)) := by
      apply add_le_add
      · exact (show (B.card:ℝ) ≤ d^2+d+1 by linarith).trans
          (le_mul_of_one_le_right (by positivity) hp)
      · exact mul_le_mul_of_nonneg_right hi (by positivity)
    _ = _ := by ring

/-- Summing over both positive square parts costs only `L²`. With
the manuscript cutoffs the exponent is `247/320`. -/
theorem integral_collision (hf : 1 < (complexForm f).roots.toFinset.card)
    (F : PlanePieces f) (bp : BombieriPila F) :
    CollisionBound 1 iHeight (iValue f) (integralFamily f) := by
  obtain ⟨C, hC, fixed⟩ := fixed_levels hf F bp
  refine ⟨73/320, C, by norm_num, hC, ?_⟩
  intro T hT S hs
  have ht : 0 < T := zero_lt_one.trans_le hT
  let L := T ^ (1/100:ℝ)
  let P := T ^ (1+1/400:ℝ)
  have hp : 1 ≤ P := Real.one_le_rpow hT (by norm_num)
  have hl : 0 ≤ L := Real.rpow_nonneg ht.le _
  let U := Icc 1 ⌊L⌋₊
  let J := U ×ˢ U
  have hJ : (J.card:ℝ) ≤ L^2 := by
    have hu : (U.card:ℝ) ≤ L := by simpa [U, Nat.card_Icc] using Nat.floor_le hl
    rw [show J = U ×ˢ U from rfl, card_product, Nat.cast_mul, sq]
    exact mul_self_le_mul_self (Nat.cast_nonneg _) hu
  have hc : (S.card:ℝ) ≤ J.card * (C*P^(3/4:ℝ)) := by
    refine card_cover_const _ J (atLevel (f := f)) ?_ ?_
    · intro z hz
      obtain ⟨-, hx, hy⟩ := hs z hz
      refine ⟨levels z, mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · exact mem_Icc.mpr ⟨part_pos z.1.property, Nat.le_floor hx.2⟩
      · exact mem_Icc.mpr ⟨part_pos z.2.property, Nat.le_floor hy.2⟩
    · rintro ⟨m,l⟩ hj
      obtain ⟨hm, hl⟩ := mem_product.mp hj
      refine fixed m l (mem_Icc.mp hm).1 (mem_Icc.mp hl).1 P hp _ ?_
      intro z hz
      obtain ⟨h, he⟩ := mem_filter.mp hz
      obtain ⟨hc, hx, hy⟩ := hs z h
      exact ⟨he, hc, hx.1, hy.1⟩
  have hp' : 0 < P := zero_lt_one.trans_le hp
  refine hc.trans ((mul_le_mul_of_nonneg_right hJ (by positivity)).trans (le_of_eq ?_))
  unfold P L
  rw [← Real.rpow_mul_natCast ht.le, ← Real.rpow_mul ht.le, mul_left_comm,
    ← Real.rpow_add ht]
  norm_num

end BeyondBox.GranvilleTwists
