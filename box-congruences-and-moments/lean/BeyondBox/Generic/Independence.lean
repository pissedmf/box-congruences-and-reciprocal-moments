module

public import BeyondBox.Generic.Ideal
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Independence over the full field of coefficient sequences

For every polynomial relation, each lifted coefficient vanishes in
the quotient. Away from the zero set of the polynomial it is divisible
by the evaluated polynomial. Where the polynomial specializes to zero
all its coefficients vanish anyway.
-/

@[expose] public section

noncomputable section

open MvPolynomial
open scoped Classical

namespace BeyondBox.Generic

variable {ι : Type*} {F : ℕ → Type*} [∀ n, Field (F n)]
  (S : ∀ n, Set (ι → F n))

variable {L : Type*} [Field L] (q : Sections S →+* L)

def ground : Subfield L where
  toSubring := (q.comp (const S)).range
  inv_mem' := by
    rintro x ⟨v,rfl⟩
    let h := q.comp (const S)
    by_cases hz : h v = 0
    · change (h v)⁻¹ ∈ h.range
      rw [hz,inv_zero]
      exact h.range.zero_mem
    refine ⟨v⁻¹, eq_inv_of_mul_eq_one_right ?_⟩
    apply mul_left_cancel₀ hz
    change h v * (h v * h v⁻¹) = h v * 1
    rw [← map_mul, ← map_mul, mul_one]
    apply congrArg h
    funext n
    change v n * (v n * (v n)⁻¹) = v n
    by_cases hn : v n = 0
    · rw [hn,zero_mul]
    rw [mul_inv_cancel₀ hn,mul_one]

def up : Base F →+* (ground S q) := (q.comp (const S)).rangeRestrict

def substitute (P : MvPolynomial ι (Base F)) : Sections S := eval₂ (const S) (point S) P

theorem specialize (P : MvPolynomial ι (Base F)) (n : ℕ) (x : S n) :
    substitute S P ⟨n,x⟩ = eval x.val (MvPolynomial.map (Pi.evalRingHom F n) P) := by
  let r := Pi.evalRingHom (fun z : Sites S => F z.1) (⟨n,x⟩ : Sites S)
  change r (eval₂ _ _ _) = _
  rw [eval₂_comp_left,eval_map]
  rfl

theorem division (P : MvPolynomial ι (Base F)) (m : ι →₀ ℕ) :
    ∃ u : Sections S, Thin S (const S (P.coeff m) - substitute S P * u) := by
  let v := substitute S P
  let c := const S (P.coeff m)
  refine ⟨fun x => c x / v x,P.totalDegree,fun n _ => ?_⟩
  let Q := MvPolynomial.map (Pi.evalRingHom F n) P
  have hz (x : S n) : v ⟨n,x⟩ = eval x.val Q := specialize S P n x
  by_cases hq : Q = 0
  · refine ⟨1,one_ne_zero,by simp,fun x _ => ?_⟩
    have hc : c ⟨n,x⟩ = 0 := by
      change Pi.evalRingHom F n (P.coeff m) = 0
      rw [← coeff_map,show MvPolynomial.map (Pi.evalRingHom F n) P = 0 from hq]
      rfl
    change c ⟨n,x⟩ - v ⟨n,x⟩ * (c ⟨n,x⟩ / v ⟨n,x⟩) = 0
    rw [hc,zero_div,mul_zero,sub_zero]
  refine ⟨Q,hq,Finset.sup_mono (support_map_subset _ _),fun x hx => ?_⟩
  change c ⟨n,x⟩ - v ⟨n,x⟩ * (c ⟨n,x⟩ / v ⟨n,x⟩) = 0
  rw [hz,mul_div_cancel₀ _ hx,sub_self]

theorem independent (h : ∀ v, Thin S v → q v = 0) :
    AlgebraicIndependent (ground S q) (q ∘ point S) := by
  rw [algebraicIndependent_iff]
  intro P hP
  have hu : Function.Surjective (up S q) := RingHom.rangeRestrict_surjective _
  obtain ⟨R,rfl⟩ := MvPolynomial.map_surjective _ hu P
  have hz : q (substitute S R) = 0 := by
    rw [substitute,eval₂_comp_left]
    rw [aeval_def,eval₂_map] at hP
    exact hP
  apply MvPolynomial.ext
  intro m
  rw [coeff_map]
  obtain ⟨u,he⟩ := division S R m
  have h₁ := h _ he
  rw [map_sub,map_mul,hz,zero_mul,sub_zero] at h₁
  exact Subtype.ext h₁

end BeyondBox.Generic
