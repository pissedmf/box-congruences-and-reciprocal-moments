module

public import BeyondBox.BranchFactors.Height

/-!
# Power saving for the discriminant height tail
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BranchFactors

variable {τ : Type*} {h W : τ → ℝ} {z C T H D δ η σ : ℝ} {S : ℝ → Finset τ}

private theorem high_block (ht : 1 ≤ T) (hz : 2 < z) (hc : 0 < C) (he : 0 < η)
    (hp : 2 ≤ T ^ (1+δ)) (hT : C ≤ T ^ (δ*z))
    {A : ℝ} (ha : 0 ≤ A)
    (hd : ∀ (H Y : ℝ), 2 ≤ H → 1 ≤ Y →
      ∀ U : Finset τ, (∀ t ∈ U, H ≤ h t ∧ h t < 2 * H ∧ Y ≤ W t) →
      (U.card : ℝ) ≤ A * H ^ η * (1 + H^2/Y))
    (U : Finset τ)
    (hU : ∀ t ∈ U, H ≤ h t ∧ h t < 2 * H)
    (hs : ∀ t ∈ U, T ^ (1+δ) ≤ h t ∧ h t ≤ T ^ D ∧ Lower h W z C T t) :
    (U.card : ℝ) ≤ A * (T ^ D) ^ η * (1 + C * T ^ (2-δ*(z-2))) := by
  have hpT : 0 < T := by linarith
  rcases U.eq_empty_or_nonempty with rfl|⟨u,hu⟩
  · rw [card_empty,Nat.cast_zero]
    positivity
  let L := max H (T ^ (1+δ))
  have hlo : T ^ (1+δ) ≤ L := le_max_right _ _
  have hl : 2 ≤ L := hp.trans hlo
  have hl' : 0 < L := by linarith
  have hhi : L ≤ T ^ D :=
    (max_le (hU _ hu).1 (hs _ hu).1).trans (hs _ hu).2.1
  have ht' := threshold ht hz hc hlo hT
  refine (hd L _ hl ht' U ?_).trans ?_
  · intro t ht
    obtain ⟨hl₀,hu₀⟩ := hU _ ht
    obtain ⟨hp₀,_,hW⟩ := hs _ ht
    have htL : L ≤ h t := max_le hl₀ hp₀
    refine ⟨htL,hu₀.trans_le (by linarith [show H ≤ L from le_max_left _ _]),?_⟩
    rw [div_le_iff₀ hc,mul_comm (W t)]
    exact le_trans (rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right htL hpT.le) (by linarith)) hW
  · exact mul_le_mul
      (mul_le_mul_of_nonneg_left (rpow_le_rpow hl'.le hhi he.le) ha)
      (add_le_add_right (high_main ht hz hlo hc) _)
      (by positivity) (by positivity)

/-- The same cutoff works with any positive saving strictly below
both 2 and δ times (z - 2). -/
theorem high_tail (hv : Pointwise h W) (hy : Dyadic h W) (hz : 2 < z)
    (hc : 0 < C) (hd : 0 < δ) (hs : σ < 2) (hσ : σ < δ*(z-2))
    (hall : ∀ᶠ T in atTop, ∀ t ∈ S T, T ^ (1+δ) ≤ h t ∧ Lower h W z C T t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ((S T).card : ℝ) ≤ K * T^(2-σ) := by
  obtain ⟨D,hD,hmax⟩ := height_envelope hv hz hc
  let g := min (2-σ) (δ*(z-2)-σ)
  have hg : 0 < g := lt_min (by linarith) (by linarith)
  have hD' : 0 < D := by linarith
  let η := g / (2*D)
  have he : 0 < η := by unfold η; positivity
  have he' : D * η + D * η = g := by unfold η; field_simp; ring
  obtain ⟨A,ha,hb⟩ := hy η he
  have hk := packingCost_pos he
  refine ⟨packingCost η * A * (1 + C),by positivity,?_⟩
  filter_upwards [hmax,hall,eventually_ge_atTop 1,
    (tendsto_rpow_atTop (by linarith : 0 < 1+δ)).eventually (eventually_ge_atTop 2),
    (tendsto_rpow_atTop (mul_pos hd (by linarith) : 0 < δ*z)).eventually
      (eventually_ge_atTop C)] with T hmax hall ht hp hT
  have hpT : 0 < T := by linarith
  have hU : ∀ t ∈ S T, 1 ≤ h t := fun t hx =>
    le_trans (by linarith : 1 ≤ T ^ (1+δ)) (hall t hx).1
  have hM : ∀ t ∈ S T, h t ≤ T ^ D :=
    fun t hx => hmax t (hU t hx) (hall t hx).2
  let b := A * (T ^ D) ^ η * (1 + C * T ^ (2-δ*(z-2)))
  have hbb : 0 ≤ b := by unfold b; positivity
  refine (pack (one_le_rpow ht hD'.le) hbb he (S T) hM
    (fun _ _ _ U hu h => high_block ht hz hc he hp hT ha hb U h
      (fun t hx => ⟨(hall t (hu hx)).1,hM t (hu hx),(hall t (hu hx)).2⟩)) hU).trans ?_
  have h1 : T ^ (D*η + D*η) ≤ T ^ (2-σ) :=
    rpow_le_rpow_of_exponent_le ht (he'.le.trans (min_le_left _ _))
  have h2 : T ^ (D*η + D*η + (2-δ*(z-2))) ≤ T ^ (2-σ) := by
    apply rpow_le_rpow_of_exponent_le ht
    linarith only [he',show g ≤ δ*(z-2)-σ from min_le_right _ _]
  rw [rpow_add hpT,rpow_add hpT,rpow_mul hpT.le] at h2
  rw [rpow_add hpT,rpow_mul hpT.le] at h1
  unfold b
  linarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ packingCost η * A),
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ packingCost η * A * C)]

end BeyondBox.BranchFactors
