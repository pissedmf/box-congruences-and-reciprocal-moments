module

public import BeyondBox.FibreFamily.Jets
public import Mathlib.Tactic.FieldSimp

/-!
# Uniformly negligible truncation of finite Taylor representatives
-/

@[expose] public section

noncomputable section

open Finset Filter Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size BeyondBox.Jet
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {A : Subfield K}
  {z r : K} {m b d : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m}
  {a t w η : ℝ} {p : K[X]}

namespace Bounds

variable (h : Bounds D A p a t w)

def cut (h : Bounds D A p a t w) (u : ℝ) : Polynomial A :=
  ∑ i ∈ p.support.filter (fun i : ℕ => (i:ℝ) ≤ u), C (⟨_,(h i).1⟩ : A) * X^i

theorem coeff (u : ℝ) (i : ℕ) :
    ((h.cut u).coeff i : K) = if (i:ℝ) ≤ u then p.coeff i else 0 := by
  rw [cut,finsetSum_coeff]
  by_cases hi : i ∈ p.support.filter (fun i : ℕ => (i:ℝ) ≤ u)
  · rw [sum_eq_single_of_mem i hi,ite_eq_left (mem_filter.mp hi).2]
    · simp
    intro j _ hj
    simp [Ne.symm hj]
  rw [sum_eq_zero (fun j hj => by
    have hne : i ≠ j := by rintro rfl; exact hi hj
    simp [hne])]
  rw [Subfield.coe_zero]
  by_cases hu : (i:ℝ) ≤ u
  · rw [ite_eq_left hu,notMem_support_iff.mp (fun hi' => hi (mem_filter.mpr ⟨hi',hu⟩))]
  rw [ite_eq_right hu]

theorem degree {u : ℝ} (hu : 0 ≤ u) : ((h.cut u).natDegree:ℝ) ≤ u := by
  by_cases hz : h.cut u = 0
  · simpa [hz] using hu
  by_contra hn
  apply leadingCoeff_ne_zero.mpr hz
  apply Subtype.ext
  exact (h.coeff u _).trans (ite_eq_right hn)

theorem high (u : ℝ) (i : ℕ) : D.high ((h.cut u).coeff i) (-a) := by
  rw [h.coeff]
  split
  · exact (h i).2.1
  exact D.zero _

theorem difference (hz : D.high z 0) (ht : 0 ≤ t) (u : ℝ) :
    D.high (aeval z (h.cut u) - p.eval z) (u*t-a-w) := by
  rw [aeval_def,eval₂_eq_eval_map,← eval_sub]
  apply eval_high hz
  intro i
  rw [coeff_sub,coeff_map]
  change D.high ((((h.cut u).coeff i):K) - p.coeff i) _
  rw [h.coeff]
  split
  · rw [sub_self]
    exact D.zero _
  rename_i hi
  rw [zero_sub]
  exact D.neg (D.lower (h i).2.2
    (by linarith [mul_le_mul_of_nonneg_right (not_le.mp hi).le ht]))

end Bounds

theorem Contact.trim (C : Contact R γ d b) (G : GaussField D A z) (j : Fin 2)
    {B : Derivation ℤ K K} {S : Set K} (hB : Allowed D A z S B)
    (n : ℕ) (hn : D.Exact (n.factorial:K) 0)
    (hη : 0 < η) (hb : b * (1/(m:ℝ)) ≤ η/2) :
    ∃ p : Polynomial A, (p.natDegree:ℝ) ≤ (γ j + η)*m ∧
      (∀ c, D.high (p.coeff c) (-(b:ℝ)/m)) ∧
      D.high ((aeval z p / z^b) * (n.factorial:K) -
        jet B n ((C.cleared z).point j)) (η/2) := by
  obtain ⟨f,hf,he⟩ := C.derivatives j hB G.exact_z.nz n
  have hi := hn.reciprocal
  rw [neg_zero] at hi
  have h := hf.scale (A.inv_mem (natCast_mem _ _)) hi
  let u : ℝ := (γ j + η)*m
  have hg := (C.motion j).nonnegative
  have hu : 0 ≤ u := by unfold u; positivity
  refine ⟨h.cut u,h.degree hu,fun c => ?_,?_⟩
  · simpa only [mul_one_div,neg_div] using h.high u c
  have hs := h.difference G.high (by positivity) u
  have ht := D.mul (D.mul hs (G.exact_z.pow b).reciprocal) hn.high
  rw [eval_mul,eval_C] at ht
  rw [he,show aeval z (h.cut u) / z^b * (n.factorial:K) - f.eval z / z^b =
      (aeval z (h.cut u) - (n.factorial:K)⁻¹ * f.eval z) * (z^b)⁻¹ * (n.factorial:K) by
        have h₀ := G.exact_z.nz
        have h₁ := hn.nz
        field_simp]
  apply D.lower ht
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast R.positive.ne'
  dsimp only [u]
  rw [mul_assoc (γ j+η),mul_one_div,div_self hm]
  linarith

end BeyondBox.FibreFamily
