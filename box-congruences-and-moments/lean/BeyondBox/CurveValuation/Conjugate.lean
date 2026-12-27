module

public import BeyondBox.CurveValuation.Normalize
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section

noncomputable section

section

/-!
# The parameter is canonical after fixing the first derivative
-/

open Polynomial
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F : Type} [Field F] {w v : PowerSeries F}

theorem faithful (hw : PowerSeries.constantCoeff w = 0) (h₁ : PowerSeries.coeff 1 w = 1) :
    Function.Injective (aeval w : F[X] →ₐ[F] PowerSeries F) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hn
  obtain ⟨q,hq,hq'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hn 0
  rw [map_zero,sub_zero] at hq hq'
  have hw' : w ≠ 0 := by
    intro he
    rw [he,map_zero] at h₁
    exact zero_ne_one h₁
  rw [hq,map_mul,map_pow,aeval_X] at hp
  have hz := (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hw')
  apply hq'
  rw [X_dvd_iff,coeff_zero_eq_eval_zero,← origin hw,hz,map_zero]

theorem polynomial_change (hw : PowerSeries.constantCoeff w = 0) (h₁ : PowerSeries.coeff 1 w = 1)
    (p q A B : F[X]) (hq : 0 < q.natDegree) (hp : aeval w p = aeval v q)
    (hb : aeval w B ≠ 0) (ha : aeval w B * v = aeval w A) :
    ∃ t : F[X], aeval w t = v := by
  let f : F[X] →ₐ[F] PowerSeries F := aeval w
  let g : F[X] →ₐ[F] RatFunc F := aeval RatFunc.X
  have hg : Function.Injective g := by
    intro p q he
    unfold g at he
    rw [RatFunc.aeval_X_left_eq_algebraMap,RatFunc.aeval_X_left_eq_algebraMap] at he
    exact RatFunc.algebraMap_injective F he
  have hb' : g B ≠ 0 := by
    intro h
    rw [show B = 0 from hg (h.trans (map_zero _).symm),map_zero] at hb
    contradiction
  let x := g A / g B
  have hv : g B * x = g A := by unfold x; rw [mul_div_cancel₀ _ hb']
  have hn : ∀ Q, f Q = 0 → g Q = 0 := fun Q h => by
    rw [show Q = 0 from faithful hw h₁ (h.trans (map_zero _).symm),map_zero]
  have he := rational f g ha hv hb' hn q p hp.symm
  rw [show g p = asRat F p from RatFunc.aeval_X_left_eq_algebraMap p] at he
  obtain ⟨t,ht⟩ := integral_preimage hq he
  have hgt : g t = x := (RatFunc.aeval_X_left_eq_algebraMap t).trans ht
  have hbt : B * t = A := hg (by rw [map_mul,hgt,hv])
  refine ⟨t,mul_left_cancel₀ hb ?_⟩
  rw [← map_mul,hbt,ha]

theorem unique {u r : Fin 2 → F[X]} (p : Series.Parameter u w) (q : Series.Parameter r v)
    (he : ∀ i, aeval w (u i) = aeval v (r i))
    (hd : ∀ i, (u i).natDegree = (r i).natDegree) : u = r := by
  obtain ⟨i,hi⟩ := q.active
  have hf := faithful p.zero p.one
  have hz : (fun i => aeval w (u i)) = (fun i => aeval v (r i)) := funext he
  have hb : aeval w (MvPolynomial.aeval u q.B) ≠ 0 := by
    rw [Series.composed,hz]
    intro h
    exact q.regular (by rw [h,map_zero])
  have ha : aeval w (MvPolynomial.aeval u q.B) * v = aeval w (MvPolynomial.aeval u q.A) := by
    rw [Series.composed,Series.composed,hz]
    exact q.ratio
  obtain ⟨t,ht⟩ := polynomial_change p.zero p.one _ _ _ _ (Nat.pos_of_ne_zero hi) (he i) hb ha
  have hc (j) : u j = (r j).comp t := hf (by rw [aeval_comp,ht,he])
  have ht' : t.natDegree = 1 := by
    have h := hd i
    rw [hc,natDegree_comp] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hi) (h.trans (Nat.mul_one _).symm)
  have hx : t = X := by
    ext n
    rcases n with _|_|n
    · rw [coeff_zero_eq_eval_zero,← origin p.zero,ht,q.zero,coeff_X_zero]
    · have h := first p.zero t
      rw [ht,p.one,q.one,mul_one] at h
      rw [← h,coeff_X_one]
    rw [coeff_eq_zero_of_natDegree_lt (by omega : t.natDegree < n+1+1),
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X]; omega)]
  exact funext fun j => by rw [hc,hx,comp_X]

end BeyondBox.CurveValuation

end

section

/-!
# Descent of every normalized coefficient by uniqueness
-/

open PowerSeries
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F E : Type} [Field F] [Field E]
    {u : Fin 2 → Polynomial F} {w : F⟦X⟧}

theorem mapConstant (φ : F →+* E) (x : F⟦X⟧) :
    constantCoeff (map φ x) = φ (constantCoeff x) := by
  rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff]

theorem constants (φ : F →+* E) :
    (algebraMap E E⟦X⟧).comp φ = (map φ).comp (algebraMap F F⟦X⟧) :=
  RingHom.ext fun a => (map_C φ a).symm

theorem mapValue (φ : F →+* E) (v : F⟦X⟧) (p : Polynomial F) :
    map φ (Polynomial.aeval v p) = Polynomial.aeval (map φ v) (p.map φ) :=
  Polynomial.map_aeval_eq_aeval_map (constants φ) _ _

theorem mapPair (φ : F →+* E) (v : F⟦X⟧) (r : Fin 2 → Polynomial F) (P : Plane F) :
    map φ (MvPolynomial.aeval (fun i => Polynomial.aeval v (r i)) P) =
    MvPolynomial.aeval (fun i => Polynomial.aeval (map φ v) ((r i).map φ)) (P.map φ) := by
  rw [MvPolynomial.map_aeval_eq_aeval_map φ _ (constants φ)]
  simp only [mapValue]

def conjugate (φ : F →+* E) (p : Series.Parameter u w) :
    Series.Parameter (fun i => (u i).map φ) (map φ w) where
  zero := by rw [mapConstant,p.zero,map_zero]
  one := by rw [coeff_map,p.one,map_one]
  A := p.A.map φ
  B := p.B.map φ
  regular := by
    rw [← mapPair,mapConstant]
    exact (map_ne_zero_iff _ φ.injective).mpr p.regular
  ratio := by rw [← mapPair,← mapPair,← map_mul,p.ratio]
  active := by
    obtain ⟨i,hi⟩ := p.active
    exact ⟨i,by rw [Polynomial.natDegree_map]; exact hi⟩

theorem canonical (k : Type) [Field k] [Algebra k F] [IsGalois k F]
    (p : Series.Parameter u w)
    (h : ∀ i n, coeff n (Polynomial.aeval w (u i)) ∈ Set.range (algebraMap k F)) :
    ∀ i n, (u i).coeff n ∈ Set.range (algebraMap k F) := by
  intro i n
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
  intro σ
  let φ := σ.toRingEquiv.toRingHom
  have hs (j) : Polynomial.aeval w (u j) = Polynomial.aeval (map φ w) ((u j).map φ) := by
    rw [← mapValue]
    ext m
    rw [coeff_map]
    obtain ⟨a,ha⟩ := h j m
    rw [← ha]
    exact (σ.commutes a).symm
  have he := unique p (conjugate φ p) hs fun _ => (Polynomial.natDegree_map _).symm
  change φ ((u i).coeff n) = _
  rw [← Polynomial.coeff_map,← congrFun he i]

end BeyondBox.CurveValuation

end
