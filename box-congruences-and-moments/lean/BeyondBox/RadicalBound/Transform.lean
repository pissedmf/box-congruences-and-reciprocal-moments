module

public import BoxMoments.Incidence.Blowup
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Operations

/-!
# The strict diagonal and the boundary on the first ordinary chart
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open BoxMoments.Incidence MvPolynomial
open scoped Pointwise

namespace Transform

variable (m : ℕ)

/-- The ambient product has `m+1` local parameters. On the first
ordinary chart, subtract one from each of the ratio coordinates. -/
def ratio (i : Fin m) : Blowup.Ring m := X i.succ - 1

def strict : Ideal (Blowup.Ring m) := Ideal.span (Set.range (ratio m))

def pull (i : Fin m) : Blowup.Ring m := Blowup.pull m i.succ - Blowup.pull m 0

def whole : Ideal (Blowup.Ring m) := Ideal.span (Set.range (pull m))

theorem pull_eq (i : Fin m) : pull m i = X 0 * ratio m i := by
  simp [pull, Blowup.pull, ratio, mul_sub]

theorem whole_eq : whole m = Ideal.span {X 0} * strict m := by
  rw [whole, strict, Ideal.span_mul_span]
  apply congrArg Ideal.span
  ext f
  rw [Set.mem_mul]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨X 0, Set.mem_singleton _, ratio m i, ⟨i, rfl⟩, (pull_eq m i).symm⟩
  · rintro ⟨a, ha, b, ⟨i, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff] at ha
    exact ⟨i, by rw [ha, pull_eq]⟩

/-- Restrict a polynomial to the claimed strict transform. -/
def restrict : Blowup.Ring m →+* Blowup.Ring m :=
  eval₂Hom C (fun i => if i = 0 then X 0 else 1)

theorem restrict_zero : restrict m (X 0) = X 0 := by
  rw [restrict, eval₂Hom_X', ite_eq_left rfl]

theorem restrict_succ (i : Fin m) : restrict m (X i.succ) = 1 := by
  rw [restrict, eval₂Hom_X', ite_eq_right (Fin.succ_ne_zero i)]

theorem kernel : strict m = RingHom.ker (restrict m) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ratio, map_sub, restrict_succ, map_one, sub_self]
  · let q := Ideal.Quotient.mk (strict m)
    have he : q = q.comp (restrict m) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [RingHom.comp_apply, restrict, eval₂Hom_C]
      intro i
      rw [RingHom.comp_apply]
      cases i using Fin.cases with
      | zero => rw [restrict_zero]
      | succ i =>
        rw [restrict_succ]
        exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i, rfl⟩)
    intro f hf
    rw [RingHom.mem_ker] at hf
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q f = 0
    rw [he, RingHom.comp_apply, hf, map_zero]

/-- Saturating the pulled-back diagonal ideal by the exceptional
parameter removes exactly the extra factor. This works as an equality
of ideals, including on the exceptional divisor. -/
theorem saturation (f : Blowup.Ring m) :
    (∃ k : ℕ, X 0 ^ k * f ∈ whole m) ↔ f ∈ strict m := by
  constructor
  · rintro ⟨k, hk⟩
    have h : X 0 ^ k * f ∈ strict m := by
      rw [whole_eq] at hk
      exact Ideal.mul_le_right hk
    rw [kernel, RingHom.mem_ker, map_mul, map_pow, restrict_zero] at h
    rw [kernel, RingHom.mem_ker]
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (X_ne_zero 0))
  · intro h
    refine ⟨1, ?_⟩
    rw [pow_one, whole_eq]
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) h

/-- At every point of the strict diagonal in this chart, the only
boundary equation left is the exceptional parameter. -/
theorem boundary {K : Type*} [CommRing K] (z : Fin (m + 1) → K)
    (h : ∀ i, eval₂Hom (Int.castRingHom K) z (ratio m i) = 0) :
    eval₂Hom (Int.castRingHom K) z (∏ i, (X i : Blowup.Ring m)) = z 0 := by
  have he (i : Fin m) : z i.succ = 1 := by
    have hi := h i
    rwa [ratio, map_sub, map_one, eval₂Hom_X', sub_eq_zero] at hi
  rw [map_prod, Fin.prod_univ_succ]
  simp only [eval₂Hom_X', he, prod_const_one, mul_one]

def adapted (i : Fin (m + 1)) : Blowup.Ring m := if i = 0 then X 0 else X i - 1

/-- The surviving boundary parameter and the normal equations have
independent differentials, including at their common zero. -/
theorem jacobian : minor (adapted m) (Function.Embedding.refl _) = 1 := by
  ext i j : 1
  change pderiv i (adapted m j) = _
  have he : pderiv i (adapted m j) = pderiv i (X j) := by
    by_cases h : j = 0
    · subst j
      rw [adapted, ite_eq_left rfl]
    rw [adapted, ite_eq_right h, map_sub, pderiv_one, sub_zero]
  rw [he, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    rw [pderiv_X_self, ite_eq_left rfl]
  rw [pderiv_X_of_ne (Ne.symm h), ite_eq_right h]

end Transform

end BeyondBox.RadicalBound
