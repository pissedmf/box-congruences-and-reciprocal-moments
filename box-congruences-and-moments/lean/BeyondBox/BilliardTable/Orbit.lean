module

public import BeyondBox.BilliardTable.Packing

/-!
# Successful labellings and their permutation fibres
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

variable {m : ℕ} {T C : ℝ} {n : Counts m}

def retained (D : Buckets (Fin m)) (n : Counts m) (F : Finset ℕ) (C : ℝ) :=
  univ.filter fun w : D.Sample n => Fine D n F w ∧ Plenty (target C m) (D.output n w)

theorem retained_mass (mt : Mertens) (hT : Wide T) (hC : 1 ≤ C) (hn : Excursion C n)
    {F : Finset ℕ} (hF : Sparse (bins mt hT.large m) F) :
    let D := bins mt hT.large m
    1 / 2 ≤ ∑ w ∈ retained D n F C, (D.model n).law.w w := by
  let D := bins mt hT.large m
  let p := (D.model n).law
  let K := 4 * (2:ℝ)^m * (1+C)
  have hk : 0 < K := by
    have : 0 < C := by linarith
    unfold K
    positivity
  let S := retained D n F C
  have hpt (w : D.Sample n) :
      K ≤ K * flag (¬Fine D n F w) + K * flag (w ∈ S) + energy D n w := by
    have he : 0 ≤ energy D n w :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => flag_nonneg _
    by_cases h : Fine D n F w
    · by_cases hl : energy D n w ≤ K
      · have hw : w ∈ S := mem_filter.mpr ⟨mem_univ _,h,
          plenty_of_energy hC D n hn.2.1 w h.1 hl⟩
        simpa [flag,h,hw] using he
      have ht := mul_nonneg hk.le (flag_nonneg (w ∈ S))
      simpa [flag,h] using (show K ≤ K * flag (w ∈ S) + energy D n w by linarith)
    have ht := mul_nonneg hk.le (flag_nonneg (w ∈ S))
    rw [show flag (¬Fine D n F w) = 1 by simp [flag,h], mul_one]
    linarith
  have hh := p.mono (x := fun _ => K) hpt
  have hsum : p.avg (fun w => flag (w ∈ S)) = ∑ w ∈ S, p.w w := by
    simp only [Law.avg, flag, mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter,
      univ_inter]
  have hadd (f g : D.Sample n → ℝ) : p.avg (fun w => f w + g w) = p.avg f + p.avg g :=
    by simp [Law.avg, mul_add, sum_add_distrib]
  rw [Law.constant, hadd, hadd, Law.mul, Law.mul, hsum] at hh
  have hb : p.avg (fun w => flag (¬Fine D n F w)) ≤ 1 / 8 := fine_prob mt hT hn.1.1 hF
  have he : p.avg (energy D n) ≤ (2:ℝ)^m * (1+C) := energy_bound mt hT hn
  change 1 / 2 ≤ ∑ w ∈ S, p.w w
  apply le_of_mul_le_mul_left _ hk
  have hb' := mul_le_mul_of_nonneg_left hb hk.le
  have hh' : 4 * p.avg (energy D n) ≤ K := by unfold K; linarith
  linarith

end BeyondBox.BilliardTable

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

open Buckets Divisor

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Buckets ι) (n : ι → ℕ)
  {w w' : D.Sample n}

omit [DecidableEq ι] in
theorem slot_injective (hw : Function.Injective (D.picked n w)) (j : ι) :
    Function.Injective (fun i => (w j i).val) := by
  intro i k h
  have he : (⟨j,i⟩ : Slot n) = ⟨j,k⟩ := hw h
  exact Fin.ext (congrArg (fun t : Buckets.Slot n => t.2.val) he)

omit [DecidableEq ι] in
theorem group_output (hw : Function.Injective (D.picked n w)) (j : ι) :
    D.group (D.output n w) j = univ.image fun i => (w j i).val := by
  have h : ListOf (D.picked n w) := ⟨D.prime_at n w, hw⟩
  rw [group, output, h.factors]
  ext p
  constructor
  · intro hp
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hp
    obtain ⟨⟨k,i⟩,_,rfl⟩ := mem_image.mp h₂
    obtain rfl : j = k := D.separate j k _ h₁ (w k i).property
    exact mem_image_of_mem _ (mem_univ i)
  intro hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact mem_inter.mpr ⟨(w j i).property, mem_image.mpr ⟨⟨j,i⟩,mem_univ _,rfl⟩⟩

omit [DecidableEq ι] in
theorem counts_output (hw : Function.Injective (D.picked n w)) :
    D.counts (D.output n w) = n := by
  funext j
  rw [counts, group_output D n hw, card_image_of_injective _ (slot_injective D n hw j),
    card_univ, Fintype.card_fin]
  rfl

omit [DecidableEq ι] in
theorem orbit (hw : Function.Injective (D.picked n w))
    (hw' : Function.Injective (D.picked n w')) (he : D.output n w = D.output n w') :
    ∃ e : Orders n, D.permute n w e = w' := by
  have hh (j : ι) (i : Fin (n j)) : ∃ k, (w j k).val = (w' j i).val := by
    have h : (w' j i).val ∈ D.group (D.output n w) j := by
      rw [he, group_output D n hw']
      exact mem_image_of_mem _ (mem_univ i)
    rw [group_output D n hw] at h
    obtain ⟨k,_,hk⟩ := mem_image.mp h
    exact ⟨k,hk⟩
  choose f hf using hh
  have hi (j : ι) : Function.Injective (f j) := by
    intro i k h
    apply slot_injective D n hw' j
    exact (hf j i).symm.trans ((congrArg (fun r => (w j r).val) h).trans (hf j k))
  let e : Orders n := fun j => Equiv.ofBijective (f j) (Finite.injective_iff_bijective.mp (hi j))
  refine ⟨e, ?_⟩
  funext j i
  exact Subtype.ext (hf j i)

theorem fibre_exact {a : ℕ} (ha : D.represented n a) :
    (univ.filter fun v : D.Sample n =>
      Function.Injective (D.picked n v) ∧ D.output n v = a) =
    (univ.image (D.permute n (Classical.choose ha))) := by
  obtain ⟨hw,he⟩ := Classical.choose_spec ha
  ext v
  constructor
  · intro hv
    obtain ⟨_,hi,h⟩ := mem_filter.mp hv
    obtain ⟨e,hf⟩ := orbit D n hw hi (he.trans h.symm)
    exact mem_image.mpr ⟨e,mem_univ _,hf⟩
  intro hv
  obtain ⟨e,_,rfl⟩ := mem_image.mp hv
  exact mem_filter.mpr ⟨mem_univ _, D.retained n hw e, (D.unchanged n _ e).trans he⟩

theorem fibre_card {a : ℕ} (ha : D.represented n a) :
    (univ.filter fun v : D.Sample n =>
      Function.Injective (D.picked n v) ∧ D.output n v = a).card = Fintype.card (Orders n) := by
  rw [fibre_exact D n ha, card_image_of_injective _
    (D.distinct n (Classical.choose_spec ha).1), card_univ]

end BeyondBox.BilliardTable
