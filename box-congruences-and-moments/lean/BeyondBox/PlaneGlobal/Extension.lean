module

public import BeyondBox.PlaneGlobal.Original

/-!
# Passing the initial gradient and chosen witnesses to the generic field
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.FibreFamily
open scoped Classical

namespace BeyondBox.PlaneGlobal

open FibreFamily.Laurent CurveValuation.Geometric

variable {k K : Type} [Field k] [Field K] {d E b : ℕ} (φ : k →+* K)

def extension : LaurentSeries k →+* LaurentSeries K where
  toFun f := f.map φ
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom
  map_add' _ _ := HahnSeries.map_add φ.toAddMonoidHom
  map_zero' := by ext i; simp
  map_one' := by ext i; simp [HahnSeries.coeff_one]

theorem extension_order (f : LaurentSeries k) (n : ℕ) :
    order (extension φ f) n ↔ order f n := by
  change order (f.map φ) n ↔ _
  simp only [order,HahnSeries.map_coeff,map_eq_zero_iff _ φ.injective]

theorem below (f : PowerSeries k) (n : ℤ) (h : n < 0) :
    (includeSeries k f).coeff n = 0 := by
  rw [includeSeries,HahnSeries.ofPowerSeries_apply,HahnSeries.embDomain_of_notMem_range]
  rintro ⟨j,hj⟩
  rw [Nat.castOrderEmbedding_apply] at hj
  omega

theorem extension_series (f : PowerSeries k) :
    extension φ (includeSeries k f) = includeSeries K (PowerSeries.map φ f) := by
  ext i
  change ((includeSeries k f).map φ).coeff i = _
  rw [HahnSeries.map_coeff]
  by_cases hi : i < 0
  · rw [below f i hi,below _ i hi,map_zero]
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat,by omega⟩
  rw [HahnSeries.ofPowerSeries_apply_coeff,HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_map]

theorem extension_t : extension φ (t k) = t K := by
  rw [t,extension_series,PowerSeries.map_X]
  rfl

theorem extension_G (P : MvPolynomial (Fin 2) (PowerSeries k)) :
    (equation (RingHom.id k) b P).map (extension φ) = equation φ b P := by
  rw [Laurent.equation,Laurent.equation,map_mul,MvPolynomial.map_C,map_inv₀,map_pow,extension_t,
    MvPolynomial.map_map]
  have he : (extension φ).comp (embed (RingHom.id k)) = embed φ := by
    apply RingHom.ext
    intro f
    rw [RingHom.comp_apply,embed,RingHom.comp_apply,PowerSeries.map_id,extension_series]
    rfl
  rw [he]

theorem extension_base (f : Fin 2 → PowerSeries k) :
    extension φ ∘ divided b f = divided b (PowerSeries.map φ ∘ f) := by
  funext i
  rw [Function.comp_apply,divided,map_mul,map_inv₀,map_pow,extension_t,extension_series]
  rfl

namespace LocalData

variable (G : LocalData k d E b)

theorem initial_gradient :
    ∃ j, ¬ order (MvPolynomial.eval (divided b (PowerSeries.map φ ∘ G.base))
      (MvPolynomial.pderiv j (equation φ b G.polynomial))) (b+1) := by
  obtain ⟨j,hj⟩ := G.gradient
  rw [← extension_order φ,MvPolynomial.map_eval,extension_base,
    ← MvPolynomial.pderiv_map,extension_G] at hj
  exact ⟨j,hj⟩

theorem initial_tests (κ : Fin 2 → ℕ) (hp : 0 < κ 0 + κ 1) (hκ : ∀ j, κ j ≤ E) :
    ∃ q ∈ flags d κ, ¬ order (MvPolynomial.eval₂Hom (Int.castRingHom (LaurentSeries K))
      (Sum.elim (divided b (PowerSeries.map φ ∘ G.base)) (equation φ b G.polynomial).coeff)
      (flag q)) (b+1) := by
  obtain ⟨q,hq,h⟩ := G.tests κ hp hκ
  rw [← extension_order φ,MvPolynomial.map_eval₂Hom] at h
  refine ⟨q,hq,?_⟩
  refine (not_congr (Iff.of_eq (congrArg (fun x => order x (b+1)) ?_))).mp h
  apply MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) _ rfl
  funext i
  cases i with
  | inl j => exact congrFun (extension_base φ G.base) j
  | inr e =>
    change extension φ ((equation (RingHom.id k) b G.polynomial).coeff e) = _
    rw [← MvPolynomial.coeff_map,extension_G]
    rfl

end LocalData

end BeyondBox.PlaneGlobal
