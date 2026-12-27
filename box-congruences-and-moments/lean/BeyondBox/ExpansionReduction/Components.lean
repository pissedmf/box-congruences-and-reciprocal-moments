module

public import BeyondBox.ExpansionReduction.Intersection

/-!
# Reduction to geometric irreducible components
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ExpansionReduction

open Polynomial
open scoped Polynomial.Bivariate

variable {p d : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)} {F : (Geo p)[X][Y]} {R : ℝ}

lemma PathFree.of_dvd {G : (Geo p)[X][Y]} (h : PathFree F) (hd : G ∣ F) :
    PathFree G := by
  intro U V hzero
  apply h
  obtain ⟨Q, rfl⟩ := hd
  rw [map_mul, hzero, zero_mul]

lemma sites_of_degree_zero (hd : F.natDegree = 0)
    (hn : ∀ y, sectionAt F y ≠ 0) : sites p A B F = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  have h := (mem_filter.mp hw).2
  rw [← sectionAt_eval] at h
  apply hn (up p w.2)
  have hdeg : (sectionAt F (up p w.2)).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (natDegree_map_le.trans hd.le)
  have he := eq_C_of_natDegree_eq_zero hdeg
  rw [he, eval_C] at h
  rw [he, h, C_0]

/-- Sum the bounds for positive outer degree components, with any fixed
set of allowed rational sites, counting repeated factors at most by degree. -/
lemma count_components (S : Finset (ZMod p × ZMod p)) (hR : 0 ≤ R)
    (hn : ∀ y, sectionAt F y ≠ 0)
    (hb : ∀ G : (Geo p)[X][Y], Irreducible G → G ∣ F → 0 < G.natDegree →
      (((sites p A B G) ∩ S).card : ℝ) ≤ R) :
    (((sites p A B F) ∩ S).card : ℝ) ≤ F.natDegree * R := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hn 0 (by simp [sectionAt])).elim
  | unit u hu =>
    have hh : u.natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((natDegree_le_of_dvd (hu.dvd : u ∣ 1) one_ne_zero).trans
        natDegree_one.le)
    simp [sites_of_degree_zero hh hn, hh]
  | mul a i ha hi ih =>
    have hh : ∀ y, sectionAt a y ≠ 0 := by
      intro y h
      unfold sectionAt at h
      apply hn y
      rw [sectionAt, Polynomial.map_mul, h, mul_zero]
    have hi' : ∀ y, sectionAt i y ≠ 0 := by
      intro y h
      unfold sectionAt at h
      apply hn y
      rw [sectionAt, Polynomial.map_mul, h, zero_mul]
    have hx := ih hh (fun G hG hd => hb G hG (dvd_mul_of_dvd_right hd i))
    have hy : (((sites p A B i) ∩ S).card : ℝ) ≤ i.natDegree * R := by
      rcases i.natDegree.eq_zero_or_pos with h0 | h0
      · simp [sites_of_degree_zero h0 hi', h0]
      · refine (hb i hi (dvd_mul_right _ _) h0).trans ?_
        exact le_mul_of_one_le_left hR (by exact_mod_cast h0)
    have hs : sites p A B (i*a) ∩ S ⊆
        (sites p A B i ∩ S) ∪ (sites p A B a ∩ S) := by
      intro w hw
      obtain ⟨hw,hS⟩ := mem_inter.mp hw
      obtain ⟨hw,hz⟩ := mem_filter.mp hw
      rw [value, evalEval_mul, mul_eq_zero] at hz
      exact mem_union.mpr (hz.imp
        (fun h => mem_inter.mpr ⟨mem_filter.mpr ⟨hw,h⟩,hS⟩)
        (fun h => mem_inter.mpr ⟨mem_filter.mpr ⟨hw,h⟩,hS⟩))
    have hc := (card_le_card hs).trans (card_union_le _ _)
    rw [natDegree_mul hi.ne_zero ha, Nat.cast_add, add_mul]
    exact le_trans (by exact_mod_cast hc) (add_le_add hy hx)

lemma irreducible_bound (hR : 0 ≤ R) (pc : PlaneEstimate p d A B R)
    (hir : Irreducible F) (hd : 0 < F.natDegree) (hf : PathFree F)
    (h : BoxDeg F d) : ((sites p A B F).card : ℝ) ≤ R + 2*d^3 := by
  by_cases hh : F ∣ twist p F
  · exact (pc F hir hh hf h).trans (le_add_of_nonneg_right (by positivity))
  · exact (show ((sites p A B F).card : ℝ) ≤ 2*d^3 by
      exact_mod_cast nonstable_bound hir hd.ne' hh hf h).trans (le_add_of_nonneg_left hR)

lemma pathfree_bound (hR : 0 ≤ R) (pc : PlaneEstimate p d A B R)
    (hf : PathFree F) (h : BoxDeg F d) :
    ((sites p A B F).card : ℝ) ≤ (d:ℝ)*(R + 2*d^3) := by
  have hn : F ≠ 0 := by
    rintro rfl
    exact hf.section_ne 0 (by simp [sectionAt])
  have hh := count_components (A := A) (B := B) (R := R + 2*d^3) univ
    (by positivity) hf.section_ne (fun G hi hd he => by
      rw [inter_univ]
      exact irreducible_bound hR pc hi he (hf.of_dvd hd) (h.of_dvd hn hd))
  rw [inter_univ] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h.1) (by positivity))

end BeyondBox.ExpansionReduction
