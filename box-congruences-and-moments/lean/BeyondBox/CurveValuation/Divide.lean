module

public import BeyondBox.CurveValuation.Split
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# A polynomial order on the specified fraction field
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F E : Type} [Field F] [Field E] {D : Value F}

theorem Poly.fractions (P : Poly D) (φ : F[X] →+* E)
    (hi : Function.Injective φ) (hs : ∀ x : E, ∃ p q, q ≠ 0 ∧ φ p = x * φ q) :
    ∃ V : Value E, ∀ p, V.v (φ p) = P.v p := by
  have choose_rate (x : E) : ∃ a : ℝ, (x = 0 → a = 0) ∧
      (x ≠ 0 → ∀ p q, q ≠ 0 → φ p = x * φ q → P.v p = a + P.v q) := by
    by_cases hx : x = 0
    · exact ⟨0,fun _ => rfl,fun h => (h hx).elim⟩
    obtain ⟨p,q,hq,hp⟩ := hs x
    have hn : p ≠ 0 := (map_ne_zero_iff _ hi).mp (by
      rw [hp]
      exact mul_ne_zero hx ((map_ne_zero_iff _ hi).mpr hq))
    refine ⟨P.v p - P.v q,fun h => (hx h).elim,?_⟩
    intro _ u w hw hu
    have he : p * w = u * q := by
      apply hi
      rw [map_mul,map_mul,hp,hu]
      ring
    have hn' : u ≠ 0 := (mul_ne_zero_iff.mp (he ▸ mul_ne_zero hn hw : u*q ≠ 0)).1
    have h := P.mul hn hw
    rw [he,P.mul hn' hq] at h
    linarith
  choose v hv hw using choose_rate
  have good (x : E) (hx : x ≠ 0) : ∃ p q, p ≠ 0 ∧ q ≠ 0 ∧ φ p = x * φ q ∧
      P.v p = v x + P.v q := by
    obtain ⟨p,q,hq,hp⟩ := hs x
    exact ⟨p,q,(map_ne_zero_iff _ hi).mp (by
      rw [hp]; exact mul_ne_zero hx ((map_ne_zero_iff _ hi).mpr hq)),
      hq,hp,hw x hx p q hq hp⟩
  refine ⟨⟨v,hv _ rfl,?_,?_⟩,?_⟩
  · intro x y hx hy
    obtain ⟨p,q,hp,hq,he,hr⟩ := good x hx
    obtain ⟨a,b,ha,hb,hf,ht⟩ := good y hy
    have h := hw (x*y) (mul_ne_zero hx hy) (p*a) (q*b) (mul_ne_zero hq hb) (by
      rw [map_mul,map_mul,he,hf]; ring)
    rw [P.mul hp ha,P.mul hq hb] at h
    linarith
  · intro x y hx hy hz
    obtain ⟨p,q,hp,hq,he,hr⟩ := good x hx
    obtain ⟨a,b,ha,hb,hf,ht⟩ := good y hy
    have hk : φ (p*b+a*q) = (x+y) * φ (q*b) := by
      rw [map_add,map_mul,map_mul,map_mul,he,hf]
      ring
    have hn := (map_ne_zero_iff _ hi).mp (hk.symm ▸
      mul_ne_zero hz ((map_ne_zero_iff _ hi).mpr (mul_ne_zero hq hb)) : φ (p*b+a*q) ≠ 0)
    have h := P.add (mul_ne_zero hp hb) (mul_ne_zero ha hq) hn
    rw [P.mul hp hb,P.mul ha hq,hw (x+y) hz _ _ (mul_ne_zero hq hb) hk,
      P.mul hq hb,min_le_iff] at h
    rw [min_le_iff]
    rcases h with h|h
    · left; linarith
    right; linarith
  intro p
  change v (φ p) = _
  by_cases hp : p = 0
  · rw [hp,map_zero,hv _ rfl,P.zero]
  have h := hw (φ p) ((map_ne_zero_iff _ hi).mpr hp) p 1 one_ne_zero
    (by rw [map_one,mul_one])
  rwa [P.one,add_zero,eq_comm] at h

theorem Poly.rational (P : Poly D) [Algebra F[X] E] [IsFractionRing F[X] E] :
    ∃ V : Value E, ∀ p, V.v (algebraMap F[X] E p) = P.v p := by
  apply P.fractions _ (IsFractionRing.injective _ _)
  intro x
  obtain ⟨p,q,hq,he⟩ := IsFractionRing.div_surjective F[X] x
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp hq
  exact ⟨p,q,hn,((div_eq_iff ((map_ne_zero_iff _
    (IsFractionRing.injective _ _)).mpr hn)).mp he)⟩

end BeyondBox.CurveValuation
