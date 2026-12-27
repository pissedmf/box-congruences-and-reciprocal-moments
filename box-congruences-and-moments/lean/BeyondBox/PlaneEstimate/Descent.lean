module

public import BeyondBox.PlaneEstimate.Convert
public import BeyondBox.Osculation.Conclusion

/-!
# Frobenius descent after one scalar normalization
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.ExpansionReduction
open scoped Classical

namespace BeyondBox.PlaneEstimate

open scoped Polynomial.Bivariate

theorem factor_constant {R : Type} [CommRing R] [IsDomain R] {F G : R[X]}
    {σ : R →+* R} (hi : Function.Injective σ) (hf : F ≠ 0) (he : F.map σ = F*G) :
    ∃ c : R, G = C c ∧ σ F.leadingCoeff = F.leadingCoeff*c := by
  have hn : F.map σ ≠ 0 := fun h => hf (Polynomial.map_injective σ hi (h.trans (by simp)))
  have hg : G ≠ 0 := fun h => hn (by rw [he,h,mul_zero])
  have hh := congrArg natDegree he
  rw [natDegree_map_eq_of_injective hi,natDegree_mul hf hg] at hh
  obtain ⟨c,hc⟩ : ∃ c, G = C c := ⟨_,eq_C_of_natDegree_eq_zero (show G.natDegree = 0 by omega)⟩
  refine ⟨c,hc,?_⟩
  rw [← leadingCoeff_map_of_injective hi,he,hc,leadingCoeff_mul,leadingCoeff_C]

variable {p d : ℕ} [Fact p.Prime] {F : (Geo p)[X][Y]}

theorem frob_twist (hf : F ≠ 0) (ht : F ∣ twist p F) :
    ∃ a c : Geo p, a ≠ 0 ∧ frobenius (Geo p) p a = a*c ∧
      (convertEq F).map (frobenius (Geo p) p) = convertEq F * MvPolynomial.C c := by
  let σ := frobenius (Geo p) p
  have hs : (FiniteField.frobeniusAlgHom (ZMod p) (Geo p)).toRingHom = σ := by
    ext z
    change z ^ Fintype.card (ZMod p) = z ^ p
    rw [ZMod.card]
  obtain ⟨G,hG⟩ := ht
  rw [twist,hs] at hG
  have hφ : Function.Injective (mapRingHom σ) := Polynomial.map_injective σ σ.injective
  obtain ⟨P,hP,hc⟩ := factor_constant hφ hf hG
  obtain ⟨c,hc',ha⟩ := factor_constant σ.injective (leadingCoeff_ne_zero.mpr hf)
    (show F.leadingCoeff.map σ = F.leadingCoeff*P from hc)
  refine ⟨_,c,leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf),ha,?_⟩
  rw [convert_map,hG,hP,hc',map_mul,convert_C,inner_C]

/-- No extension coefficients are passed to the strict estimate. -/
theorem descend (hf : F ≠ 0) (ht : F ∣ twist p F) (hd : BoxDeg F d) :
    ∃ (G : MV (ZMod p)) (u : Geo p), u ≠ 0 ∧ G.totalDegree ≤ d+d+1 ∧
      G.map (up p) = MvPolynomial.C u * convertEq F := by
  obtain ⟨a,c,ha,hac,hh⟩ := frob_twist hf ht
  let P := MvPolynomial.C a⁻¹ * convertEq F
  have hc : c ≠ 0 := fun h => ((_root_.map_ne_zero (frobenius (Geo p) p)).mpr ha)
    (hac.trans (by rw [h,mul_zero]))
  have hp : P.map (frobenius (Geo p) p) = P := by
    unfold P
    have hca : (a*c)⁻¹*c = a⁻¹ := by field_simp
    rw [map_mul,MvPolynomial.map_C,map_inv₀,hac,hh,mul_comm (convertEq F),← mul_assoc,
      ← map_mul,hca]
  obtain ⟨G,hG⟩ := Mixed.descend P hp
  refine ⟨G,a⁻¹,inv_ne_zero ha,?_,hG⟩
  have he : G.totalDegree = (G.map (up p)).totalDegree := by
    rw [MvPolynomial.totalDegree,MvPolynomial.totalDegree,
      MvPolynomial.support_map_of_injective _ (up p).injective]
  change G.map (up p) = P at hG
  rw [he,hG]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    rw [MvPolynomial.totalDegree_C,zero_add]
    exact (convert_degree hd).trans (Nat.le_succ _))

theorem rigid {P : MV (Geo p)} {u : Geo p} (hu : u ≠ 0)
    (hP : P = MvPolynomial.C u * convertEq F) (hf : PathFree F) :
    Osculation.PathFree P := by
  intro f h i
  rw [hP,map_mul,MvPolynomial.aeval_C,convert_along] at h
  have hn : algebraMap (Geo p) (Geo p)[X] u ≠ 0 :=
    (_root_.map_ne_zero (algebraMap (Geo p) (Geo p)[X])).mpr hu
  have hh := hf _ _ ((mul_eq_zero.mp h).resolve_left hn)
  fin_cases i
  · exact hh.1
  · exact hh.2

end BeyondBox.PlaneEstimate
