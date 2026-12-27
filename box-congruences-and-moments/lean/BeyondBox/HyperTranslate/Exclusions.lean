module

public import BeyondBox.HyperTranslate.Degree

/-!
# Counting the partners lost to the separation and gcd cuts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Size (segmentN multiple_count)

variable {q M r : ℕ} {D : ℝ}

def closeTo (M r : ℕ) (D : ℝ) :=
  (segmentN M).filter fun s : ℕ => |(r:ℝ)-s| ≤ (M:ℝ)/D

def commonWith (M r : ℕ) (D : ℝ) :=
  (segmentN M).filter fun s => D ≤ (Nat.gcd r s:ℝ)

def discarded (M : ℕ) (D : ℝ) := (segmentN M ×ˢ segmentN M) \ separated M D

theorem close_card (M r : ℕ) (hd : 0 ≤ D) :
    ((closeTo M r D).card:ℝ) ≤ 1+2*((M:ℝ)/D) := by
  let S := closeTo M r D
  rcases S.eq_empty_or_nonempty with he|hs
  · change (S.card:ℝ) ≤ _
    rw [he, card_empty, Nat.cast_zero]
    positivity
  let u := S.min' hs
  let v := S.max' hs
  have hu := S.min'_mem hs
  have hv := S.max'_mem hs
  have hu' : |(r:ℝ)-u| ≤ (M:ℝ)/D := (mem_filter.mp hu).2
  have hv' : |(r:ℝ)-v| ≤ (M:ℝ)/D := (mem_filter.mp hv).2
  have hS : S ⊆ Icc u v := fun w hw =>
    mem_Icc.mpr ⟨S.min'_le w hw, S.le_max' w hw⟩
  have huv : u ≤ v+1 := (S.min'_le v hv).trans (Nat.le_succ _)
  refine (Nat.cast_le.mpr (card_le_card hS)).trans ?_
  rw [Nat.card_Icc, Nat.cast_sub huv, Nat.cast_add, Nat.cast_one]
  linarith only [(abs_le.mp hu').2,(abs_le.mp hv').1]

theorem common_card (hr : r ∈ segmentN M) (hm : M ≤ q) (hd : 0 < D) :
    ((commonWith M r D).card:ℝ) ≤ tauMax q * ((M:ℝ)/D) := by
  let V := r.divisors.filter fun d : ℕ => D ≤ (d:ℝ)
  let S := fun d => (segmentN M).filter fun s => d ∣ s
  have hr0 := (mem_Icc.mp hr).1
  have hrq := (mem_Icc.mp hr).2.trans hm
  have hs : commonWith M r D ⊆ V.biUnion S := by
    intro s hs
    obtain ⟨hs',hd'⟩ := mem_filter.mp hs
    exact mem_biUnion.mpr ⟨r.gcd s, mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, Nat.ne_of_gt hr0⟩, hd'⟩,
      mem_filter.mpr ⟨hs',Nat.gcd_dvd_right _ _⟩⟩
  have ht : (V.card:ℝ) ≤ tauMax q :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans (HyperCompletion.le_envelope
      (fun j => (j.divisors.card:ℝ)) hr0 (hrq.trans (Nat.le_self_pow (by decide : 2 ≠ 0) q)))
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (common_bound ?_).trans (mul_le_mul_of_nonneg_right ht (by positivity))
  intro d hd'
  have he : (S d).card = M/d := multiple_count M d
  rw [he]
  exact Nat.cast_div_le.trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd (mem_filter.mp hd').2)

theorem separated_swap (M : ℕ) (D : ℝ) :
    ∀ p ∈ separated M D, p.swap ∈ separated M D := by
  rintro ⟨r,s⟩ hp
  obtain ⟨h,he,hf⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨mem_product.mpr (mem_product.mp h).symm,?_,?_⟩
  · simpa only [Prod.swap_prod_mk, abs_sub_comm (s:ℝ) (r:ℝ)] using he
  · simpa only [Prod.swap_prod_mk, Nat.gcd_comm s r] using hf

theorem discarded_swap (M : ℕ) (D : ℝ) :
    ∀ p ∈ discarded M D, p.swap ∈ discarded M D := by
  intro p hp
  obtain ⟨h,h'⟩ := mem_sdiff.mp hp
  refine mem_sdiff.mpr ⟨mem_product.mpr (mem_product.mp h).symm, fun he => h' ?_⟩
  simpa using separated_swap M D _ he

theorem discarded_degree (hm : M ≤ q) (hd : 0 < D) (hD : D ≤ M) :
    degreeAtMost M (discarded M D) ((3+tauMax q)*((M:ℝ)/D)) := by
  refine degree_symmetric sdiff_subset (discarded_swap _ _) ?_
  intro r hr
  have hc : ((discarded M D).filter fun p => p.1 = r).card ≤
      (closeTo M r D ∪ commonWith M r D).card := by
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · rintro ⟨u,v⟩ hp
      obtain ⟨hs,he⟩ := mem_filter.mp hp
      change u = r at he
      subst u
      obtain ⟨hm',hs'⟩ := mem_sdiff.mp hs
      have hv := (mem_product.mp hm').2
      by_cases hsep : (M:ℝ)/D < |(r:ℝ)-v|
      · exact mem_union_right _ (mem_filter.mpr ⟨hv,le_of_not_gt
          (fun hh => hs' (mem_filter.mpr ⟨hm',hsep,hh⟩))⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hv, le_of_not_gt hsep⟩)
    · intro p hp q hq he
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
  refine (Nat.cast_le.mpr (hc.trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  have ht : 1 ≤ (M:ℝ)/D := (one_le_div hd).mpr hD
  linarith only [close_card M r hd.le, common_card hr hm hd, ht]

theorem floor_ge_gap {K g : ℕ} (hg : 0 < g) (hl : (g:ℝ) ≤ D) (hk : 2*D^2 ≤ K) :
    D ≤ ((K/g:ℕ):ℝ) := by
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
  have he : (K:ℝ) < ((K/g:ℕ):ℝ)*g+g := by
    have he : K < (K/g)*g+g := by
      have h₁ := Nat.mod_add_div K g
      have h₂ := Nat.mod_lt K hg
      rw [mul_comm (K/g)]
      omega
    exact_mod_cast he
  have h₁ : D*g ≤ D^2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hl (by linarith)
  by_contra! h
  linarith only [mul_lt_mul_of_pos_right h (show 0 < (g:ℝ) by positivity), he, h₁,
    (show (g:ℝ) ≤ D*g by exact le_mul_of_one_le_left (by positivity) (hg'.trans hl)), hk]

end BeyondBox.HyperTranslate
