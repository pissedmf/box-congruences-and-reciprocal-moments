module

public import BeyondBox.CurveValuation.Arc
public import BeyondBox.Size.Source

@[expose] public section

noncomputable section

section

/-!
# From simultaneous polynomial solutions to a canonical normalized parameter
-/

open MvPolynomial BeyondBox.Jet BeyondBox.Eliminant
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F E L : Type} [Field F] [Field E] [Field L] [CharZero F]
    (G : Direction F) (K : Subfield F)

omit [CharZero F] in
theorem coeffs_motion (hK : G.coeffs ≤ K) (i : Fin 2) (n : ℕ) :
    PowerSeries.coeff n (motion G i) ∈ K := by
  rw [motion,expCoeff]
  refine K.div_mem (hK (G.generator ⟨n,?_⟩)) (natCast_mem K _)
  unfold Direction.XY
  split
  · exact Or.inl rfl
  exact Or.inr rfl

abbrev restricted (hK : G.coeffs ≤ K) (i : Fin 2) : PowerSeries K :=
  PowerSeries.mk fun n => ⟨_,coeffs_motion G K hK i n⟩

omit [CharZero F] in
theorem restricted_map (hK : G.coeffs ≤ K) :
    PowerSeries.map K.subtype ∘ restricted G K hK = motion G := by
  funext i
  ext n
  rw [Function.comp_apply,PowerSeries.coeff_map,restricted,PowerSeries.coeff_mk]
  rfl

theorem arc (hK : G.coeffs ≤ K) (φ : F →+* L)
    {d : ℕ} (h : ∃ P, Small G d P) (hp : solution φ G d) :
    ∃ T : Arc K, T.z = restricted G K hK ∧ T.HasPath (φ.comp K.subtype) := by
  obtain ⟨P,hP,hu⟩ := smooth G h
  have hm : P ∈ Set.range (MvPolynomial.map K.subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨e,_,rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨_,hK (hP.2.2 e)⟩,rfl⟩
  obtain ⟨Q,hQ⟩ := hm
  let z := restricted G K hK
  let x := PowerSeries.constantCoeff ∘ z
  have hz : PowerSeries.map K.subtype ∘ z = motion G := restricted_map G K hK
  have hx : K.subtype ∘ x = G.XY := by
    funext i
    change K.subtype (PowerSeries.constantCoeff (z i)) = G.XY i
    rw [← mapConstant,show PowerSeries.map K.subtype (z i) = motion G i from congrFun hz i,
      initial]
  have he : eval x (pderiv 1 Q) ≠ 0 := by
    intro ha
    apply hu
    rw [← hQ,← hx,pderiv_map,← eval_change,ha,map_zero]
  have h₁ : PowerSeries.coeff 1 (z 0) ≠ 0 := by
    intro ha
    apply moves G
    rw [← hz,Function.comp_apply,PowerSeries.coeff_map,ha,map_zero]
  have hv : aeval z Q = 0 := by
    apply PowerSeries.map_injective _ K.subtype.injective
    rw [map_zero,arc_change,hQ,hz,lies G hP.2.1]
  refine ⟨⟨x,z,Q,fun _ => rfl,h₁,he,hv⟩,rfl,?_⟩
  obtain ⟨p,hd,ho,hf⟩ := hp
  refine ⟨p,hd,?_,?_⟩
  · intro i
    rw [ho,← hx]
    rfl
  change aeval p (Q.map (φ.comp K.subtype)) = 0
  rw [← MvPolynomial.map_map,hQ]
  exact hf _ hP.2.1

theorem parameter (hK : G.coeffs ≤ K) (φ : F →+* L)
    [Algebra K E] [IsAlgClosed E] [IsGalois K E] {d : ℕ}
    (h : ∃ P, Small G d P) (hp : solution φ G d) :
    ∃ (u : Fin 2 → Polynomial E) (w : PowerSeries E), Nonempty (Series.Parameter u w) ∧
      (∀ i, Polynomial.aeval w (u i) =
        PowerSeries.map (algebraMap K E) (restricted G K hK i)) ∧
      (∀ i n, (u i).coeff n ∈ Set.range (algebraMap K E)) := by
  obtain ⟨T,hz,ht⟩ := arc G K hK φ h hp
  rw [← hz]
  exact T.parametrized _ ht

end BeyondBox.CurveValuation

end

section

/-!
# Polynomial normalization directly from the independent rows and contact
-/

open Filter BeyondBox.Size BeyondBox.Jet BeyondBox.Eliminant
open scoped Classical

namespace BeyondBox.CurveValuation

variable {ι : Type} {U : Stream ι} {V : Window U} (B : Source V)
    {E L : Type} [Field E] [Field L] [CharZero L] [IsAlgClosed L]

local instance : Module ℤ U.Limit := AddCommGroup.toIntModule _

theorem coefficients (hg : U.Growing) {C : ℕ}
    (hc : ∀ᶠ i in U.l, 0 < B.r i ∧ V.l i + V.u i ≤ B.r i*C) :
    ∃ H, Small B.direction (2*(4*C+3)) H := by
  let _ := U.char_zero hg
  have hm : B.samples.table.Many C := hc
  have hs := B.samples.table.singular B.direction hg B.samples.data.realizes _
    (B.samples.table.wins hm (Table.enough C _ rfl))
  obtain ⟨H,hH,hd,he,hz,hk⟩ := B.direction.small_field hs
  exact ⟨H,hH,⟨hd,he,hz⟩,hk⟩

theorem source_parameter (K : Subfield U.Limit) (hK : B.direction.coeffs ≤ K)
    (φ : U.Limit →+* L) [Algebra K E] [IsAlgClosed E] [IsGalois K E]
    (hg : U.Growing) {C : ℕ}
    (hc : ∀ᶠ i in U.l, 0 < B.r i ∧ V.l i + V.u i ≤ B.r i*C) (hr : Family.Projection L) :
    ∃ (u : Fin 2 → Polynomial E) (w : PowerSeries E), Nonempty (Series.Parameter u w) ∧
      (∀ i, Polynomial.aeval w (u i) =
        PowerSeries.map (algebraMap K E) (restricted B.direction K hK i)) ∧
      (∀ i n, (u i).coeff n ∈ Set.range (algebraMap K E)) := by
  let _ := U.char_zero hg
  have hm : B.samples.table.Many C := hc
  exact parameter _ _ hK φ (coefficients B hg hc)
    (B.samples.table.parametrizes B.direction φ hg B.samples.data.realizes hm hr _)

theorem controlled (x : U.Limit) (hx : x ∈ B.direction.coeffs) : V.Ratio x :=
  Window.controlled B.direction
    (B.samples.data.jets _ B.samples.data.belongs B.samples.first)
    (B.samples.data.jets _ B.samples.data.belongs B.samples.second) x hx

end BeyondBox.CurveValuation

end
