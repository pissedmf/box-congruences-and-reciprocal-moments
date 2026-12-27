module

public import BeyondBox.FibreFamily.Gauss

/-!
# A Gauss valuation has transcendental reduction
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {A : Subfield K} {z : K}

theorem lift_integral (p : Polynomial (ground D A)) :
    ∃ q : K[X], ∃ h : Integral D A q, h.reduce = p := by
  have hh (i : ℕ) : ∃ a : D.ring, (a:K) ∈ A ∧ D.red a = (p.coeff i : D.Res) ∧
      (i ∉ p.support → a = 0) := by
    by_cases hi : i ∈ p.support
    · obtain ⟨x,hx,he⟩ := (p.coeff i).property
      exact ⟨x,hx,he,fun h => False.elim (h hi)⟩
    exact ⟨0,A.zero_mem,by rw [notMem_support_iff.mp hi,map_zero]; rfl,fun _ => rfl⟩
  choose a ha hr hs using hh
  let q := ∑ i ∈ p.support, C (a i : K) * X^i
  have hc (i) : q.coeff i = (a i:K) := by
    dsimp only [q]
    rw [finsetSum_coeff,sum_eq_single i]
    · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
    · intro j _ hj
      rw [coeff_C_mul_X_pow,ite_eq_right hj.symm]
    intro hi
    rw [coeff_C_mul_X_pow,ite_eq_left rfl,hs i hi]
    rfl
  have h : Integral D A q := by
    constructor
    · intro i
      rw [hc]
      exact ha i
    intro i
    rw [hc]
    exact D.nonnegative _
  refine ⟨q,h,?_⟩
  ext i
  rw [h.coeff]
  exact (congrArg D.red (Subtype.ext (hc i) : D.inside (h.high i) = a i)).trans (hr i)

theorem gauss_iff (hz : D.high z 0) :
    Transcendental (ground D A) (D.red (D.inside hz)) ↔
    ∀ p : K[X], (∀ i, p.coeff i ∈ A) → ∀ t : ℝ,
      (D.high (p.eval z) t ↔ ∀ i, D.high (p.coeff i) t) := by
  refine ⟨fun ht _ hp _ => gauss hz ht hp,?_⟩
  rintro h ⟨p,hp,he⟩
  obtain ⟨q,hq,rfl⟩ := lift_integral p
  obtain ⟨y,hy,hr⟩ := hq.evaluate hz
  have hu : ∃ t : ℝ, 0 < t ∧ D.high (y:K) t := by
    by_contra! hn
    have hu := Scale.exact_of_bound (D.nonnegative y) (fun t ht =>
      le_of_not_gt fun hh => hn t hh ht)
    exact (D.unit_iff y).mpr hu (hr.trans he)
  obtain ⟨t,ht,hh⟩ := hu
  rw [hy] at hh
  apply hp
  ext i
  rw [hq.coeff,coeff_zero]
  exact D.vanishes (D.inside (hq.high i)) _ ht ((h _ hq.mem t).mp hh i)

end BeyondBox.FibreFamily
