module

public import BeyondBox.SignedTest.Budget
public import BeyondBox.SignedTest.Spacing
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Removing common factors from the nearby lattice points
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest


open Plane SparseSieve

variable {U L H z : ℝ} {q : ℕ} {a m : ℤ} {S : Finset (ℤ × ℤ)}

private theorem cover {ι κ : Type} {s : Finset ι} {t : Finset κ}
    (f : κ → Finset ι) {A : ℝ}
    (hs : ∀ i ∈ s, ∃ j ∈ t, i ∈ f j)
    (hb : ∀ j ∈ t, ((f j).card:ℝ) ≤ A) :
    (s.card:ℝ) ≤ t.card*A := by
  have h : s ⊆ t.biUnion f := fun i hi => mem_biUnion.mpr (hs i hi)
  calc
    _ ≤ ((∑ j ∈ t, (f j).card : ℕ):ℝ) :=
      Nat.cast_le.mpr ((card_le_card h).trans card_biUnion_le)
    _ ≤ ∑ _j ∈ t, A := by rw [Nat.cast_sum]; exact sum_le_sum hb
    _ = _ := by rw [sum_const,nsmul_eq_mul]

private theorem fiber_count (hq : 0 < q) (ha : IsCoprime a (q:ℤ))
    (hU : 0 < U) (hs : S ⊆ pairs U L q a)
    (hm : ∀ p ∈ S, p.2 = m)
    {d : ℕ} (hd : 0 < d) (hc : d.Coprime q) (h : ∀ p ∈ S, (d:ℤ) ∣ p.1) :
    (S.card:ℝ) ≤ U/q/d+1 := by
  have h' (p) (hp : p ∈ S) : a*p.1 ≡ m [ZMOD q] := by
    rw [← hm p hp]
    exact (mem_pairs.mp (hs hp)).2.2.2.2
  have hh : (S.card:ℝ) ≤ U/((q*d:ℕ):ℝ)+1 := by
    apply spaced Prod.fst (Nat.mul_pos hq hd) hU.le (in_fiber hm)
    · intro p hp r hr
      linarith [(mem_pairs.mp (hs hp)).2.1,(mem_pairs.mp (hs hr)).1]
    · intro p hp r hr
      rw [Nat.cast_mul]
      exact hc.symm.isCoprime.mul_dvd (same_residue ha (h' p hp) (h' r hr))
        (dvd_sub (h p hp) (h r hr))
  rw [Nat.cast_mul] at hh
  exact hh.trans_eq (by ring)

private theorem discard_at_q (hq : 0 < q) (ha : IsCoprime a (q:ℤ))
    (hU : 0 < U) (hL : 0 < L) (hz : 0 < z)
    (hs : S ⊆ pairs U L q a) (hb : (q.divisors.card:ℝ) ≤ H)
    (h : ∀ p ∈ S, ∃ d : ℕ, z ≤ (d:ℝ) ∧ d ∣ q ∧ (d:ℤ) ∣ p.2) :
    (S.card:ℝ) ≤ H*(2*(L/z)*(U/q+1)) := by
  let P := q.divisors.filter (fun d : ℕ => z ≤ (d:ℝ))
  have hP : (P.card:ℝ) ≤ H := (Nat.cast_le.mpr (card_filter_le _ _)).trans hb
  apply le_trans _ (mul_le_mul_of_nonneg_right hP (show 0 ≤ 2*(L/z)*(U/q+1) by positivity))
  apply cover (fun d : ℕ => S.filter (fun p => (d:ℤ) ∣ p.2))
  · intro p hp
    obtain ⟨d,hd,hq',hm⟩ := h p hp
    exact ⟨d,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hq',hq.ne'⟩,hd⟩,mem_filter.mpr ⟨hp,hm⟩⟩
  intro d hd
  let Y := (Ioc 0 ⌊L⌋).filter fun m : ℤ => (d:ℤ) ∣ m
  have hdz := (mem_filter.mp hd).2
  have hdp : 0 < d := Nat.cast_pos.mp (hz.trans_le hdz)
  have hy : (Y.card:ℝ) ≤ 2*(L/z) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hL.le hz hdz) (show (0:ℝ) ≤ 2 by norm_num))
    refine multiples (fun m => m) hdp hL.le (fun _ _ _ _ he => he) ?_
    intro m hm
    obtain ⟨hm,hmd⟩ := mem_filter.mp hm
    obtain ⟨hm,hm'⟩ := mem_Ioc.mp hm
    rw [abs_of_pos (show 0 < (m:ℝ) by exact_mod_cast hm)]
    exact ⟨hm.ne',Int.le_floor.mp hm',hmd⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ U/q+1))
  apply fibers Prod.snd Y
  · intro p hp
    obtain ⟨hp,hd'⟩ := mem_filter.mp hp
    obtain ⟨_,_,hm,hm',_⟩ := mem_pairs.mp (hs hp)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by exact_mod_cast hm,Int.le_floor.mpr hm'⟩,hd'⟩
  intro m _
  let T := (S.filter (fun p => (d:ℤ) ∣ p.2)).filter (fun p => p.2 = m)
  have hh := fiber_count (S := T) (m := m) hq ha hU
    ((filter_subset _ _).trans ((filter_subset _ _).trans hs))
    (fun _ h => (mem_filter.mp h).2) (d := 1) (by decide) (Nat.coprime_one_left _)
    (fun _ _ => by simp)
  simpa using hh

private theorem discard_away (hq : 0 < q) (ha : IsCoprime a (q:ℤ))
    (hU : 0 < U) (hL : 0 < L) (hz : 0 < z) (hH : 0 ≤ H)
    (hs : S ⊆ pairs U L q a) (hb : DivisorBudget L H)
    (h : ∀ p ∈ S, ∃ d : ℕ, z ≤ (d:ℝ) ∧ d.Coprime q ∧
      (d:ℤ) ∣ p.1 ∧ (d:ℤ) ∣ p.2) :
    (S.card:ℝ) ≤ L*(H*(U/q/z+1)) := by
  have hy : ((Ioc 0 ⌊L⌋).card:ℝ) ≤ L := by
    rw [Int.card_Ioc,sub_zero,← Int.cast_natCast,
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr hL.le)]
    exact Int.floor_le _
  apply le_trans _ (mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ H*(U/q/z+1)))
  apply fibers Prod.snd (Ioc 0 ⌊L⌋)
  · intro p hp
    obtain ⟨_,_,hm,hm',_⟩ := mem_pairs.mp (hs hp)
    exact mem_Ioc.mpr ⟨by exact_mod_cast hm,Int.le_floor.mpr hm'⟩
  intro m hm
  obtain ⟨hm,hm'⟩ := mem_Ioc.mp hm
  let P := m.natAbs.divisors.filter (fun d : ℕ => z ≤ (d:ℝ) ∧ d.Coprime q)
  have hm₀ := Int.natAbs_pos.mpr hm.ne'
  have hP : (P.card:ℝ) ≤ H := by
    apply (Nat.cast_le.mpr (card_filter_le _ _)).trans
    apply hb m.natAbs hm₀
    rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos (show (0:ℝ) < m by exact_mod_cast hm)]
    exact Int.le_floor.mp hm'
  apply le_trans _ (mul_le_mul_of_nonneg_right hP (by positivity : 0 ≤ U/q/z+1))
  apply cover (fun d : ℕ => (S.filter (fun p => p.2 = m)).filter (fun p => (d:ℤ) ∣ p.1))
  · intro p hp
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    obtain ⟨d,hd,hc,hdx,hdy⟩ := h p hp'
    rw [he] at hdy
    exact ⟨d,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hdy,hm₀.ne'⟩,hd,hc⟩,
      mem_filter.mpr ⟨hp,hdx⟩⟩
  intro d hd
  obtain ⟨_,hdz,hc⟩ := mem_filter.mp hd
  have hdp := Nat.cast_pos.mp (hz.trans_le hdz)
  apply le_trans _ (add_le_add
    (div_le_div_of_nonneg_left (show 0 ≤ U/q by positivity) hz hdz) (le_refl 1))
  exact fiber_count (m := m) hq ha hU
    ((filter_subset _ _).trans ((filter_subset _ _).trans hs))
    (fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2) hdp hc (fun _ hp => (mem_filter.mp hp).2)

def pruningCost (U L z H : ℝ) (q : ℕ) : ℝ :=
  H*(2*(L/z)*(U/q+1)) + L*(H*(U/q/z+1))

theorem pruning (hq : 0 < q) (ha : IsCoprime a (q:ℤ))
    (hU : 0 < U) (hL : 0 < L) (hH : 0 ≤ H)
    (hb : DivisorBudget L H) (hb' : (q.divisors.card:ℝ) ≤ H) :
    ((sift (pairs U L q a) den ((size U L q)^((1:ℝ)/4))).card:ℝ) ≤
      (family U L q a).card + pruningCost U L ((size U L q)^((1:ℝ)/4)) H q := by
  let T := sift (pairs U L q a) den ((size U L q)^((1:ℝ)/4))
  let z := (size U L q)^((1:ℝ)/4)
  let A := T.filter fun p => ∃ d : ℕ, z ≤ (d:ℝ) ∧ d ∣ q ∧ (d:ℤ) ∣ p.2
  let W := T.filter fun p => ∃ d : ℕ, z ≤ (d:ℝ) ∧ d.Coprime q ∧
    (d:ℤ) ∣ p.1 ∧ (d:ℤ) ∣ p.2
  have hz : 0 < z := by unfold z size; positivity
  have ht : T ⊆ pairs U L q a := filter_subset _ _
  have hA := discard_at_q (S := A) hq ha hU hL hz ((filter_subset _ _).trans ht)
    hb' (fun _ h => (mem_filter.mp h).2)
  have hW := discard_away (S := W) hq ha hU hL hz hH ((filter_subset _ _).trans ht)
    hb (fun _ h => (mem_filter.mp h).2)
  have hsub : T ⊆ family U L q a ∪ (A ∪ W) := by
    intro p hp
    obtain ⟨hx,hr⟩ := mem_filter.mp hp
    by_cases hc : IsCoprime p.2 p.1
    · exact mem_union_left _ (mem_family.mpr ⟨hx,hr,hc⟩)
    have hnc : ¬ p.2.natAbs.Coprime p.1.natAbs := by
      rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_eq_natAbs_gcd_natAbs] at hc
      exact hc
    obtain ⟨d,hd,hdm,hdQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hdm' := Int.natCast_dvd.mpr hdm
    have hdQ' := Int.natCast_dvd.mpr hdQ
    have hQp := hU.trans (den_range hU.le hx).1
    have hdQ'' : d ∣ den p := by
      rw [← Int.natCast_dvd_natCast,den_eq hU.le hx]
      exact hdQ'
    have hzd : z ≤ (d:ℝ) := hr d (hd.mem_primeFactors hdQ'' (Nat.cast_pos.mp hQp).ne')
    apply mem_union_right
    by_cases hdq : d ∣ q
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,d,hzd,hdq,hdm'⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,d,hzd,hd.coprime_iff_not_dvd.mpr hdq,hdQ',hdm'⟩)
  have hh : T.card ≤ (family U L q a).card + (A.card + W.card) :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have hu := Nat.cast_le (α := ℝ) |>.mpr hh
  rw [Nat.cast_add,Nat.cast_add] at hu
  exact hu.trans (add_le_add le_rfl (add_le_add hA hW))

end BeyondBox.SignedTest
