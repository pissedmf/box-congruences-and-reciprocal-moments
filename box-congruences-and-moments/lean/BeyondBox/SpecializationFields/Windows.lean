module

public import BeyondBox.SpecializationFields.Unequal
public import BeyondBox.BranchFactors.Cutoff

/-!
# Narrow height windows for unequal branch degrees
-/

@[expose] public section

noncomputable section

open Finset Real Filter BoxMoments.Geometry BeyondBox.BranchFactors
open scoped Classical

namespace BeyondBox.SpecializationFields

variable {τ ι : Type*} [Fintype ι] {A : Reduced τ} {m B : ℕ} {pairs : Datum → Prop}
    {S : ℝ → Finset τ} {δ σ : ℝ}

def middleBand (A : Reduced τ) (S : ℝ → Finset τ) (δ t : ℝ) :=
  (S t).filter fun x => t ^ (1-δ) ≤ A.h x ∧ A.W x ≤ t ^ ((1 : ℝ)/100) ∧ A.h x ≤ t ^ (1+δ)

def belowCeiling (A : Reduced τ) (S : ℝ → Finset τ) (δ t : ℝ) :=
  (S t).filter fun x => A.h x ≤ t ^ (1+δ)

theorem ceiling_tail (Z : Cover A ι m B) (hv : Truncated pairs) (M : Models pairs A)
    (hd : 0 < δ) (hs : σ < 2) (hg : σ < δ * ((B : ℝ)/m - 2))
    (hS : ∀ᶠ t in atTop, ∀ x ∈ S t, (Z.disc x : ℝ) ≤ t ^ B) :
    Upper (fun t => (S t \ belowCeiling A S δ t).card) (2-σ) := by
  apply Z.height_tail hv M hd hs hg
  filter_upwards [hS] with t h
  intro x hx
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
  exact ⟨le_of_not_ge (fun h' => hn (mem_filter.mpr ⟨hm,h'⟩)),h x hm⟩

theorem middle_tail {K : Type*} [Field K] {r : ℕ} {F : SplitForm K r}
    (A₀ : PrimitiveChart F A.h A.F) (Z : Cover A ι m B)
    (hv : Truncated pairs) (M : Models pairs A)
    (hd : 0 < δ) (hd' : δ ≤ 1 / 1000) (hs : σ ≤ δ) (hg : σ < δ * ((B : ℝ)/m - 2))
    (hS : ∀ᶠ t in atTop, ∀ x ∈ S t, (Z.disc x : ℝ) ≤ t ^ B) :
    Upper (fun t => (S t \ middleBand A S δ t).card) (2-σ) := by
  let low := fun t => (S t).filter fun x => A.h x < t ^ (1-δ)
  let wide := fun t => (S t).filter fun x =>
    A.h x ≤ t ^ (1+δ) ∧ t ^ ((1 : ℝ)/100) < A.W x
  have hc := ceiling_tail Z hv M hd (by linarith : σ < 2) hg hS
  have hl : Upper (fun t => (low t).card) (2-σ) := by
    refine ⟨9,by norm_num,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    have ht₀ := zero_le_one.trans ht
    refine (small_height A₀ (one_le_rpow ht (by linarith : 0 ≤ 1-δ)) (low t)
      (fun _ hx => (mem_filter.mp hx).2.le)).trans ?_
    rw [← rpow_mul_natCast ht₀]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ht
      (by push_cast; linarith)) (by norm_num)
  have hw : Upper (fun t => (wide t).card) (2-σ) := by
    refine Upper.weaken (a := 2*(1+δ)-1/100+1/1000) ?_ (by linarith)
    refine low_tail (A := A) (C := 1) (u := 1+δ) (α := 1/100)
      (radical_tail hv M).2 (by linarith) (by norm_num) (by linarith) (by norm_num) ?_
      (1/1000) (by norm_num)
    apply Eventually.of_forall
    intro t x hx
    obtain ⟨hh,he⟩ := (mem_filter.mp hx).2
    exact ⟨hh,by rw [one_mul]; exact he.le⟩
  apply ((hc.add hl).add hw).mono
  apply Eventually.of_forall
  intro t
  have sub : S t \ middleBand A S δ t ⊆ S t \ belowCeiling A S δ t ∪ low t ∪ wide t := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    rcases le_or_gt (A.h x) (t ^ (1+δ)) with h|h
    · rcases le_or_gt (t ^ (1-δ)) (A.h x) with h₁|h₁
      · have hu : t ^ ((1:ℝ)/100) < A.W x := lt_of_not_ge
          (fun h₂ => hn (mem_filter.mpr ⟨hx,h₁,h₂,h⟩))
        exact mem_union_right _ (mem_filter.mpr ⟨hx,h,hu⟩)
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,h₁⟩))
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr
      ⟨hx,fun hm => (not_le.mpr h) (mem_filter.mp hm).2⟩))
  exact_mod_cast (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl))

end BeyondBox.SpecializationFields
