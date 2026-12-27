module

public import BeyondBox.FibreFamily.Gauss
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Adjoining the base root leaves the lifted rational residue field unchanged
-/

@[expose] public section

noncomputable section

open Finset Polynomial IntermediateField BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {B P : Subfield K} {r : K} {t : ℝ}

theorem ground_mono (D : Scale K) (h : B ≤ P) : ground D B ≤ ground D P := by
  rintro x ⟨a,ha,he⟩
  exact ⟨a,h ha,he⟩

theorem nonzero_factor {p : Polynomial B} (hp : p ≠ 0) :
    ∃ j : ℕ, ∃ q : Polynomial B, p = X^j*q ∧ q.coeff 0 ≠ 0 := by
  let s := support_nonempty.mpr hp
  let j := p.support.min' s
  have hj : j ∈ p.support := min'_mem _ _
  have hd : X^j ∣ p := X_pow_dvd_iff.mpr (fun i hi =>
    notMem_support_iff.mp (fun h => hi.not_ge (min'_le _ _ h)))
  obtain ⟨q,hq⟩ := hd
  refine ⟨j,q,hq,?_⟩
  have hn := mem_support_iff.mp hj
  rw [hq,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self] at hn
  exact hn

theorem root_leading (C : D.Constants B.subtype) (hr : D.Exact r t)
    (ht : 0 < t) {p : Polynomial B} (hp : p ≠ 0) :
    ∃ (j : ℕ) (a : D.ring), aeval r p = r^j*(a:K) ∧
      D.red a ∈ ground D B ∧ D.red a ≠ 0 := by
  obtain ⟨j,q,hq,hn⟩ := nonzero_factor hp
  let z := D.inside (D.lower hr.high ht.le)
  let a : D.ring := q.eval₂ C.lift z
  have ha : (a:K) = aeval r q := by
    change D.ring.subtype (q.eval₂ C.lift z) = _
    rw [hom_eval₂,aeval_def]
    rfl
  have he : D.red a = C.reduce (q.coeff 0) := by
    dsimp only [a]
    rw [hom_eval₂,D.vanishes z t ht hr.high]
    change q.eval₂ C.reduce 0 = _
    rw [← map_zero C.reduce,eval₂_at_apply,← coeff_zero_eq_eval_zero]
  refine ⟨j,a,?_,?_,?_⟩
  · rw [hq,map_mul,map_pow,aeval_X,ha]
  · exact ⟨C.lift (q.coeff 0),(q.coeff 0).property,he.symm⟩
  rw [he]
  exact (map_ne_zero_iff C.reduce C.reduce.injective).mpr hn

theorem root_reduction (C : D.Constants B.subtype) (hr : D.Exact r t)
    (ht : 0 < t) :
    ground D (IntermediateField.adjoin B {r}).toSubfield = ground D B := by
  apply le_antisymm _ (ground_mono D (fun x hx =>
    (IntermediateField.adjoin B {r}).algebraMap_mem (⟨x,hx⟩ : B)))
  rintro y ⟨x,hx,rfl⟩
  by_cases hx₀ : D.red x = 0
  · rw [hx₀]
    exact (ground D B).zero_mem
  have hx' := (D.unit_iff x).mp hx₀
  obtain ⟨p,q,he⟩ := (mem_adjoin_simple_iff B (α := r) (x:K)).mp hx
  have hp : p ≠ 0 := by
    intro h
    rw [h,map_zero,zero_div] at he
    exact hx'.nz he
  have hq : aeval r q ≠ 0 := by
    intro h
    rw [h,div_zero] at he
    exact hx'.nz he
  obtain ⟨i,a,ha,ga,na⟩ := root_leading C hr ht hp
  obtain ⟨j,b,hb,gb,nb⟩ := root_leading C hr ht (show q ≠ 0 by
    intro h
    exact hq (by rw [h,map_zero]))
  rw [eq_div_iff hq,ha,hb] at he
  have h₁ := hx'.mul ((hr.pow j).mul ((D.unit_iff b).mp nb))
  have h₂ := (hr.pow i).mul ((D.unit_iff a).mp na)
  rw [he,zero_add,add_zero] at h₁
  rw [add_zero] at h₂
  have hij : j = i := by
    have h := mul_right_cancel₀ ht.ne' (le_antisymm (h₂.bound h₁.high) (h₁.bound h₂.high))
    exact_mod_cast h
  rw [hij,mul_left_comm] at he
  have hh : x*b = a := Subtype.ext (mul_left_cancel₀ (pow_ne_zero _ hr.nz) he)
  have hz : D.red x = D.red a / D.red b := by
    rw [eq_div_iff nb,← map_mul,hh]
  rw [hz]
  exact (ground D B).div_mem ga gb

end BeyondBox.FibreFamily
