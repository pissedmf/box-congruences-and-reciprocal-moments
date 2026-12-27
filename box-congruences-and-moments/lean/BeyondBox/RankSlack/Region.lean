module

public import BeyondBox.RankSlack.Level
public import BeyondBox.RankSlack.Form

/-!
# Semialgebraic lattice sets and the ordinary translate estimate
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RankSlack

open BeyondBox.GranvilleCount BeyondBox.TwistParameters

open Polynomial

def interval (P : ℝ) := Icc (-(⌊P⌋₊:ℤ)) (⌊P⌋₊:ℤ)

def region (f : ℤ[X]) (n : ℕ) (positive : Bool) (P B : ℝ) :=
  (interval P ×ˢ interval P).filter fun v =>
    ((v.1:ℝ),(v.2:ℝ)) ∈ level (realForm f n) positive P B

/-- Barroero--Widmer, Theorem 1.3, specialized to single square-lattice
translates of the variable box and level set. No primitivity or
square-part condition is imposed. -/
def BW (f : ℤ[X]) (n : ℕ) (positive : Bool) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ P B : ℝ, 1 ≤ P → 0 < B →
    PlaneLattice (region f n positive P B) (realArea (realForm f n) positive P B) P C

variable {f : ℤ[X]} {n : ℕ} {positive : Bool} {P B : ℝ} {v : Plane.Pair}

private lemma mem_interval (hp : 0 ≤ P) (x : ℤ) :
    x ∈ interval P ↔ |(x:ℝ)| ≤ P := by
  rw [interval,mem_Icc,← abs_le,← Int.natCast_natAbs,Nat.cast_le,Nat.le_floor_iff hp]
  simp

theorem region_mem (hd : f.natDegree ≤ n) (hp : 0 ≤ P) :
    v ∈ region f n positive P B ↔
      Binary.height v ≤ P ∧ Binary.evaluate n f.coeff v ≠ 0 ∧
      (positive = true → 0 < Binary.evaluate n f.coeff v) ∧
      |(Binary.evaluate n f.coeff v:ℝ)| ≤ B := by
  rw [region,mem_filter,mem_product,mem_interval hp,mem_interval hp,
    Binary.height,max_le_iff,evaluate_eq hd]
  have he : realForm f n ((v.1:ℝ),(v.2:ℝ)) = (formZ f n v:ℝ) :=
    (form_cast f n v).symm
  simp only [level,Set.mem_ofPred_eq,mem_squareBox,he,abs_pos,ne_eq,Int.cast_eq_zero,Int.cast_pos]
  tauto

theorem region_box (h : RegularForm (realForm f n) n) (hn : 6 ≤ n)
    (hd : f.natDegree ≤ n) (hp : 0 ≤ P) (hv : v ∈ region f n positive P B) :
    v ≠ 0 ∧ (v.1.natAbs:ℝ) ≤ P ∧ (v.2.natAbs:ℝ) ≤ P := by
  obtain ⟨hb,he,_⟩ := (region_mem hd hp).mp hv
  refine ⟨?_,by simpa [Binary.height,max_le_iff] using hb⟩
  intro hz
  apply he
  rw [evaluate_eq hd,← Int.cast_eq_zero (α := ℝ),form_cast]
  change realForm f n ((v.1:ℝ),(v.2:ℝ)) = 0
  subst v
  simp only [Prod.fst_zero,Prod.snd_zero,Int.cast_zero]
  change realForm f n 0 = 0
  simpa [zero_pow (show n ≠ 0 by omega)] using h.homogeneous 0 (0,0)

lemma enlarge {D : Finset Plane.Pair} {V C K : ℝ}
    (h : PlaneLattice D V P C) (hp : 0 ≤ P) (hc : C ≤ K) :
    PlaneLattice D V P K := by
  intro d hd z
  exact (h d hd z).trans (mul_le_mul_of_nonneg_right hc (by positivity))

end BeyondBox.RankSlack
