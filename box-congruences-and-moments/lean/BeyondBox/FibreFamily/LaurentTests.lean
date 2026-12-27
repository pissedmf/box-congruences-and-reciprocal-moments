module

public import BeyondBox.FibreFamily.LaurentData

/-!
# Equivalence of the original Laurent and finite integer tests
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K k σ : Type} [Field K] [Field k] {D : Scale K} {A : Subfield K}
  {r : K} {m b d : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m}

namespace Laurent

theorem scalar_homogenize {F : Type} [CommRing F] (u : F) (b : ℕ) {g f : σ → F}
    (h : ∀ i, g i = u^b * f i) (P : MvPolynomial σ ℤ) :
    homogenize u g b P = u^(b*P.totalDegree) * MvPolynomial.eval₂Hom (Int.castRingHom F) f P := by
  rw [homogenize,MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_eq,mul_sum,pow_mul]
  apply sum_congr rfl
  intro e he
  have cast (z : ℤ) : Int.castRingHom F z = (z:F) := rfl
  simp only [h,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,cast]
  have hl : (∑ i ∈ e.support, e i) ≤ P.totalDegree := MvPolynomial.le_totalDegree he
  let w := ∑ i ∈ e.support, e i
  have hp : (u^b)^P.totalDegree = (u^b)^(P.totalDegree-w)*(u^b)^w := by
    rw [← pow_add,Nat.sub_add_cancel hl]
  rw [hp]
  dsimp only [w]
  ring

namespace Data

variable (T : Data R γ d b k) (hg : T.gradient) (hc : T.contact)

theorem input_scale (i : Fin 2 ⊕ Exponent) :
    includeSeries K ((T.formal hg hc).inputs i) = t K^((d+1)*b)*T.input i := by
  cases i with
  | inl j =>
    change includeSeries K (T.base j * PowerSeries.X^(d*b)) =
      t K^((d+1)*b)*((t K^b)⁻¹ * includeSeries K (T.base j))
    rw [map_mul,map_pow,show includeSeries K PowerSeries.X = t K from rfl,
      add_mul,one_mul,pow_add,mul_assoc,mul_inv_cancel_left₀ (pow_ne_zero b t_ne_zero),mul_comm]
  | inr e =>
    have he := congrArg (fun P : Plane (LaurentSeries K) => P.coeff e)
      (expansion (b := b) T.embed T.total)
    change ((clear d b T.polynomial).map (Laurent.embed T.embed)).coeff e =
      (MvPolynomial.C (t K ^ ((d+1)*b)) * weighted (RingHom.id _) (t K^b)⁻¹
        (equation T.embed b T.polynomial)).coeff e at he
    rw [MvPolynomial.coeff_map,MvPolynomial.coeff_C_mul,weighted.coefficient,
      RingHom.id_apply] at he
    change includeSeries K (PowerSeries.map T.embed ((clear d b T.polynomial).coeff e) *
      (PowerSeries.X^b)^(e 0+e 1)) = t K^((d+1)*b) * (equation T.embed b T.polynomial).coeff e
    rw [map_mul,map_pow,map_pow,show includeSeries K PowerSeries.X = t K from rfl]
    change Laurent.embed T.embed ((clear d b T.polynomial).coeff e) * (t K^b)^(e 0+e 1) = _
    rw [he,mul_assoc,mul_assoc,← mul_pow,inv_mul_cancel₀ (pow_ne_zero b t_ne_zero),
      one_pow,mul_one]

theorem formal_passes (P : Test) : (T.formal hg hc).passes P ↔ T.passes P := by
  have he := (map_homogenize (includeSeries K) PowerSeries.X (T.formal hg hc).inputs
    ((d+1)*b) P).trans (scalar_homogenize (t K) _ (T.input_scale hg hc) P)
  have ha : (d+1)*b*P.totalDegree = allowance P d * b := by unfold allowance; ring
  rw [ha] at he
  rw [Formal.passes,passes,Nat.add_assoc,shift he]

theorem raw_passes (P : Test) (h : allowance P d * b ≤ 2*m) :
    (T.formal hg hc).raw.passes P ↔ T.passes P :=
  ((T.formal hg hc).passes_iff P h).trans (T.formal_passes hg hc P)

end Data

end Laurent

end BeyondBox.FibreFamily
