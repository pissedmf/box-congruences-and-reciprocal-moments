module

public import BeyondBox.TwistRank.Full
public import BeyondBox.TwistRank.Stabilizer
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Finite projective stabilizers of squarefree binary forms
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.TwistRank

namespace Mobius

open BeyondBox.TwistKummer

variable {K : Type*} [Field K] [CharZero K] {g n : ℕ}

theorem eval_transform₂ (M : Mobius) {F : ℚ[X]} (hd : F.natDegree ≤ n)
    {x y : K} (h : M.num.eval₂ (algebraMap ℚ K) x = y*M.den.eval₂ (algebraMap ℚ K) x) :
    (M.transform n F).eval₂ (algebraMap ℚ K) x =
      F.eval₂ (algebraMap ℚ K) y * M.den.eval₂ (algebraMap ℚ K) x ^ n := by
  rw [transform,eval₂_finsetSum,eval₂_eq_sum (p := F) (x := y),Polynomial.sum_def,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hl := (le_natDegree_of_mem_supp i hi).trans hd
  have hm : M.den.eval₂ (algebraMap ℚ K) x^i * M.den.eval₂ (algebraMap ℚ K) x^(n-i) =
      M.den.eval₂ (algebraMap ℚ K) x^n := by
    rw [← pow_add, Nat.add_sub_of_le hl]
  rw [eval₂_mul,eval₂_mul,eval₂_C,eval₂_pow,eval₂_pow,h,mul_pow,mul_assoc,
    mul_assoc,hm,mul_assoc]

theorem preserve_root {M : Mobius} (F : BinaryForm g) (hs : M.Equivalent F F)
    {x y : K} (hx : (affine F).eval₂ (algebraMap ℚ K) x = 0)
    (hd : M.den.eval₂ (algebraMap ℚ K) x ≠ 0)
    (he : M.num.eval₂ (algebraMap ℚ K) x = y*M.den.eval₂ (algebraMap ℚ K) x) :
    (affine F).eval₂ (algebraMap ℚ K) y = 0 := by
  obtain ⟨-,a,-,ha⟩ := hs
  have e := M.eval_transform₂ (regular F).upper he
  rw [← M.pull_transform,ha,eval₂_mul,hx,mul_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (pow_ne_zero _ hd)

/-- An affine branch can map to infinity. Recording that possibility
separately avoids choosing a common affine chart in advance. -/
theorem finite_binary (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    {G : Type*} (M : G → Mobius)
    (distinct : ∀ i j, i ≠ j → (M i).num*(M j).den ≠ (M j).num*(M i).den)
    (F : BinaryForm g) (hg : 2 ≤ g) (hs : ∀ i, (M i).Equivalent F F) : Finite G := by
  let p := (affine F).map (algebraMap ℚ K)
  let B := p.roots.toFinset
  have hp : p ≠ 0 := map_ne_zero (regular F).nonzero
  have hsep : (affine F).Separable :=
    PerfectField.separable_iff_squarefree.mpr (regular F).squarefree
  have hB : 3 ≤ #B := by
    have hse : p.Separable := hsep.map
    unfold B
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hse),
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
    unfold p
    rw [natDegree_map]
    have := (regular F).lower
    omega
  have hroot (x : K) : x ∈ B ↔ (affine F).eval₂ (algebraMap ℚ K) x = 0 := by
    unfold B
    rw [Multiset.mem_toFinset,mem_roots hp,IsRoot]
    unfold p
    rw [eval_map]
  let hit (i : G) (t : ↥B) : Option ↥B → Prop
    | none => (M i).den.eval₂ (algebraMap ℚ K) (t : K) = 0
    | some u => (M i).num.eval₂ (algebraMap ℚ K) (t : K) =
        (u : K) * (M i).den.eval₂ (algebraMap ℚ K) (t : K)
  have step (i : G) (t : ↥B) : ∃ z, hit i t z := by
    by_cases hz : (M i).den.eval₂ (algebraMap ℚ K) (t : K) = 0
    · exact ⟨none,hz⟩
    have he := (div_mul_cancel₀ ((M i).num.eval₂ (algebraMap ℚ K) (t : K)) hz).symm
    have hy := preserve_root F (hs i) ((hroot _).mp t.2) hz he
    exact ⟨some ⟨_,(hroot _).mpr hy⟩,he⟩
  choose f hf using step
  refine finite_stabilizer M distinct B hB f ?_
  intro i j t hij
  have hi := hf i t
  have hj := hf j t
  rw [hij] at hi
  cases hz : f j t with
  | none =>
    simp only [hz,hit] at hi hj
    rw [hi,hj,mul_zero,mul_zero]
  | some u =>
    simp only [hz,hit] at hi hj
    rw [hi,hj]
    ring

end Mobius
end BeyondBox.TwistRank
