module

public import BeyondBox.ExpansionReduction.Cover
public import BeyondBox.ExpansionReduction.Template

/-!
# Constant leading coefficient rows outside polynomial shifts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ExpansionReduction

open Polynomial
open scoped Polynomial.Bivariate

open BeyondBox.StructuredEnergy

variable {p d : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
variable {F : (ZMod p)[X][Y]} {R : ℝ}

/-- At a fixed target parameter, only d cubed source rows can have a line. -/
lemma few_sources (h : BoxDeg F d) (he : 0 < F.natDegree) (hp : d < p)
    (hL : F.leadingCoeff.natDegree = 0) (hn : ¬ ShiftForm F)
    {z : ZMod p} (hz : z ∈ good F B) :
    ((good F B).filter fun y => (lines (sectionAt F y) (sectionAt F z)).Nonempty).card ≤ d^3 := by
  let Q := sectionAt F z
  have hq : Q.natDegree = F.natDegree := good_degree hz
  have hq' : Q.leadingCoeff ≠ 0 := by
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (he.trans_eq hq.symm))
  let E : Finset (ZMod p) := univ.filter fun a => a^F.natDegree = 1
  let S (a : ZMod p) := (good F B).filter fun y =>
    ∃ b, sectionAt F y = Q.comp (C a * X + C b)
  have hP : (X^F.natDegree - C (1 : ZMod p)).natDegree = F.natDegree := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_C]; exact he),
      natDegree_X_pow]
  have hE : E.card ≤ d := by
    refine (card_root_bound (ne_zero_of_natDegree_gt (he.trans_eq hP.symm))
      (f := id) Function.injective_id.injOn ?_).trans (hP.trans_le h.1)
    intro a ha
    rw [eval_sub, eval_C, eval_pow, eval_X, sub_eq_zero]
    exact (mem_filter.mp ha).2
  have hS (a : ZMod p) (ha : a ∈ E) : (S a).card ≤ d^2 := by
    have ha0 : a ≠ 0 := by
      intro h0
      have h1 := (mem_filter.mp ha).2
      rw [h0, zero_pow he.ne'] at h1
      exact zero_ne_one h1
    exact fixed_slope_card h h.1 hq he (cast_nonzero he (h.1.trans_lt hp)) ha0 hn
      (fun _ hy => (mem_filter.mp hy).2)
  refine le_trans (card_le_card (t := E.biUnion S) ?_)
    (card_biUnion_le.trans ((sum_le_sum hS).trans ?_))
  · intro y hy
    obtain ⟨hy,⟨ℓ,hℓ⟩⟩ := mem_filter.mp hy
    have hlead : (sectionAt F y).leadingCoeff = Q.leadingCoeff := by
      rw [good_lead hy, show Q = sectionAt F z from rfl, good_lead hz,
        eq_C_of_natDegree_eq_zero hL, eval_C, eval_C]
    have hpow := (lines_slope hq hℓ).2
    rw [hlead] at hpow
    exact mem_biUnion.mpr ⟨ℓ.1, mem_filter.mpr ⟨mem_univ _,
      mul_right_cancel₀ hq' (hpow.trans (one_mul _).symm)⟩,
      mem_filter.mpr ⟨hy,ℓ.2,(mem_lines.mp hℓ).2⟩⟩
  · rw [sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hE).trans (by rw [show d * d ^ 2 = d ^ 3 by ring])

/-- The plane input bounds all nonexceptional pairs of rows. -/
lemma good_rare (h : BoxDeg F d) (he : 0 < F.natDegree) (hp : d < p)
    (hR : 0 ≤ R) (pc : PlaneEstimate p d A A R)
    (hL : F.leadingCoeff.natDegree = 0) (hn : ¬ ShiftForm F) :
    RareLines A (good F B) (value F) (d^3 * B.card) ((d:ℝ)*(1+R+2*d^3)) := by
  let U := good F B
  let V := (U ×ˢ U).filter fun w => (lines (sectionAt F w.1) (sectionAt F w.2)).Nonempty
  have hU : U ⊆ B := (good_regular (A := A) (B := B) h he).sub
  refine ⟨V, ?_, ?_⟩
  · refine (card_group (S := V) (T := U) (d := d^3) Prod.snd
      (fun _ hw => (mem_product.mp (mem_filter.mp hw).1).2) ?_).trans ?_
    · intro z hz
      refine (card_le_card_of_injOn Prod.fst ?_ ?_).trans (few_sources h he hp hL hn hz)
      · intro w hw
        obtain ⟨hm, hwz⟩ := mem_filter.mp hw
        obtain ⟨hw',hh⟩ := mem_filter.mp hm
        subst z
        exact mem_filter.mpr ⟨(mem_product.mp hw').1, hh⟩
      · intro v hv w hw hvw
        exact Prod.ext hvw (((mem_filter.mp hv).2).trans ((mem_filter.mp hw).2).symm)
    · rw [mul_comm]
      exact Nat.mul_le_mul_left _ (card_le_card hU)
  · intro y hy z hz hv
    refine separated_count (good_degree hy) (good_degree hz) he h.1 hp hR pc _ ?_ ?_
    · intro w _ ℓ hℓ _
      exact hv (mem_filter.mpr ⟨mem_product.mpr ⟨hy,hz⟩,ℓ,hℓ⟩)
    · intro w hw
      simp only [sectionAt_eval]
      exact mem_filter.mp hw

end BeyondBox.ExpansionReduction
