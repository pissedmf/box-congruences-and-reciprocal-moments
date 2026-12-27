module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Exceptional blocks and column omissions
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.RandomOscillation

variable {J l : ℕ}

/-- There are `l+1` columns per block. The first is determined by the
conditioning information. For a set of entire blocks to drop, this gives
the corresponding set of omitted columns, including every first column. -/
def omissions (l : ℕ) (s : Finset (Fin J)) : Finset (Fin (J * (l+1))) :=
  (((s ×ˢ univ) ∪ (univ ×ˢ {(0 : Fin (l+1))}))).image finProdFinEquiv

lemma omissions_card (s : Finset (Fin J)) :
    (omissions l s).card ≤ s.card * (l+1) + J := by
  refine card_image_le.trans ?_
  refine (card_union_le _ _).trans ?_
  simp

lemma omissions_card_real {s : Finset (Fin J)} {η : ℝ}
    (hs : (s.card : ℝ) ≤ 2 * η * J) (hη : 1 ≤ η * (l+1 : ℝ)) :
    ((omissions l s).card : ℝ) ≤ 3 * η * (J * (l+1 : ℝ)) := by
  have hc : ((omissions l s).card : ℝ) ≤ s.card * (l+1 : ℝ) + J := by
    exact_mod_cast omissions_card s
  have h1 := mul_le_mul_of_nonneg_right hs (show 0 ≤ (l+1 : ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg (α := ℝ) J)
  linarith

/-- A non-omitted position is an interior point of a retained block. -/
lemma outside_omissions {s : Finset (Fin J)} {k : Fin (J * (l+1))}
    (hk : k ∉ omissions l s) :
    ∃ j ∉ s, ∃ i : Fin l, k = finProdFinEquiv (j, i.succ) := by
  obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective k
  have hj : j ∉ s := fun h => hk (mem_image.mpr ⟨(j,i), by simp [h], rfl⟩)
  refine ⟨j, hj, ?_⟩
  cases i using Fin.cases with
  | zero => exact False.elim (hk (mem_image.mpr ⟨(j,0), by simp, rfl⟩))
  | succ i => exact ⟨i, rfl⟩

/-- The scalar products at every interior of each retained block are small. -/
def Survives (s : Finset (Fin J)) (X : Fin (J * (l+1)) → ℝ) (t : Fin J → ℝ) : Prop :=
  ∀ j ∉ s, ∀ i : Fin l, |X (finProdFinEquiv (j, i.succ))| ≤ t j

lemma Survives.column {s : Finset (Fin J)} {X : Fin (J * (l+1)) → ℝ} {t : Fin J → ℝ}
    (h : Survives s X t) {k : Fin (J * (l+1))} (hk : k ∉ omissions l s) :
    |X k| ≤ t (finProdFinEquiv.symm k).1 := by
  obtain ⟨j,hj,i,rfl⟩ := outside_omissions hk
  rw [Equiv.symm_apply_apply]
  exact h j hj i

/-- Charges come only from good blocks. Each dictates one exponential saving,
regardless of how many interior positions violate the cutoff in that block. -/
def charges (bad : Finset (Fin J)) (X : Fin (J * (l+1)) → ℝ) (t : Fin J → ℝ) :
    Finset (Fin J) :=
  univ.filter fun j => j ∉ bad ∧ ∃ i : Fin l, t j < |X (finProdFinEquiv (j,i.succ))|

lemma survives_union_charges (bad : Finset (Fin J)) (X : Fin (J * (l+1)) → ℝ)
    (t : Fin J → ℝ) : Survives (bad ∪ charges bad X t) X t := by
  intro j hj i
  have hs := not_or.mp (mt mem_union.mpr hj)
  exact le_of_not_gt fun he =>
    hs.2 (mem_filter.mpr ⟨mem_univ _, hs.1, i, he⟩)

/-- Either enough factors are small, or a legal exceptional set remains. -/
lemma charge_dichotomy {bad : Finset (Fin J)} {X : Fin (J * (l+1)) → ℝ}
    {t : Fin J → ℝ} {η d : ℝ} {a : Fin J → ℝ} (hd : 0 ≤ d)
    (hb : (bad.card : ℝ) ≤ η * J) (h0 : ∀ j, 0 ≤ a j) (h1 : ∀ j, a j ≤ 1)
    (hc : ∀ j ∈ charges bad X t, a j ≤ exp (-d)) :
    (∏ j, a j) ≤ exp (-d * (η * J)) ∨
      ∃ s : Finset (Fin J), (s.card : ℝ) ≤ 2 * η * J ∧ Survives s X t := by
  let c := charges bad X t
  by_cases h : (c.card : ℝ) ≤ η * J
  · right
    refine ⟨bad ∪ c, ?_, survives_union_charges _ _ _⟩
    have hcard : ((bad ∪ c).card : ℝ) ≤ bad.card + (c.card : ℝ) := by
      exact_mod_cast card_union_le bad c
    linarith
  · left
    have hfac : (∏ j ∈ c, a j) ≤ ∏ _j ∈ c, exp (-d) :=
      prod_le_prod₀ (fun j _ => h0 j) hc
    rw [prod_const, ← Real.exp_natCast_mul] at hfac
    have hrest : (∏ j ∈ cᶜ, a j) ≤ 1 :=
      prod_le_one₀ (fun j _ => h0 j) (fun j _ => h1 j)
    rw [← prod_mul_prod_compl c a]
    refine (mul_le_of_le_one_right (prod_nonneg fun j _ => h0 j) hrest).trans ?_
    refine hfac.trans (exp_le_exp.mpr ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonpos_left (le_of_not_ge h) (neg_nonpos.mpr hd)

end BeyondBox.RandomOscillation
