module

public import BeyondBox.DivisorProfile.DigitLaw
public import BeyondBox.DivisorProfile.Stick

/-!
# Exchangeability and insertion in the product probability space
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace BeyondBox.DivisorProfile

section

variable {E : Type*} [MeasurableSpace E]

def prepend (p : (ℕ → E) × E) : ℕ → E
  | 0 => p.2
  | i+1 => p.1 i

@[fun_prop] theorem measurable_prepend : Measurable (prepend (E := E)) := by
  apply Measurable.of_eval
  rintro (_|i)
  · exact measurable_snd
  · exact (measurable_pi_apply i).comp measurable_fst

def iid (μ : Measure E) [IsProbabilityMeasure μ] := Measure.infinitePi (fun _ : ℕ => μ)

instance iid_prob (μ : Measure E) [IsProbabilityMeasure μ] : IsProbabilityMeasure (iid μ) := by
  unfold iid
  infer_instance

theorem prepend_preserving (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving prepend ((iid μ).prod μ) (iid μ) := by
  refine ⟨measurable_prepend, Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  let I := (s.erase 0).image (fun i => i-1)
  have hI (j : ℕ) : j ∈ I ↔ j+1 ∈ s := by
    simp only [I, mem_image, mem_erase]
    constructor
    · rintro ⟨i,⟨hi,hi'⟩,he⟩
      rwa [show j+1 = i by omega]
    · exact fun h => ⟨j+1,⟨Nat.succ_ne_zero _,h⟩,rfl⟩
  have hJ : I.image Nat.succ = s.erase 0 := by
    ext i
    cases i with
    | zero => simp
    | succ i => simp [hI]
  let A := if 0 ∈ s then t 0 else Set.univ
  have he : prepend ⁻¹' Set.pi (s : Set ℕ) t =
      (Set.pi (I : Set ℕ) fun j => t (j+1)) ×ˢ A := by
    ext p
    constructor
    · intro hp
      refine ⟨fun j hj => hp (j+1) ((hI j).mp hj), ?_⟩
      by_cases h0 : 0 ∈ s
      · simpa only [A, ite_eq_left h0] using (show p.2 ∈ t 0 from hp 0 h0)
      · simp [A,h0]
    · rintro ⟨hp,hq⟩ (_|i) hi
      · change p.2 ∈ t 0
        simpa only [A, ite_eq_left (show 0 ∈ s from hi)] using hq
      · exact hp i ((hI i).mpr hi)
  rw [Measure.map_apply measurable_prepend (.pi s.countable_toSet (by simpa)), he,
    Measure.prod_prod, iid, Measure.infinitePi_pi _ (fun j hj => ht _ ((hI j).mp hj))]
  have hp : ∏ j ∈ I, μ (t (j+1)) = ∏ i ∈ s.erase 0, μ (t i) := by
    rw [← hJ, prod_image (Nat.succ_injective.injOn)]
  rw [hp]
  by_cases h0 : 0 ∈ s
  · simpa only [A, ite_eq_left h0] using prod_erase_mul s (fun i => μ (t i)) h0
  · simp [A, h0]

theorem reindex_preserving (μ : Measure E) [IsProbabilityMeasure μ] (e : ℕ ≃ ℕ) :
    MeasurePreserving (fun ξ : ℕ → E => ξ ∘ e) (iid μ) (iid μ) := by
  refine ⟨Measurable.of_eval (fun i => measurable_pi_apply (e i)), ?_⟩
  have h := Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => μ) e.symm
  have he : (fun ξ : ℕ → E => ξ ∘ e) = MeasurableEquiv.piCongrLeft (fun _ => E) e.symm := by
    funext ξ i
    obtain ⟨j,rfl⟩ := e.symm.surjective i
    rw [Function.comp_apply, Equiv.apply_symm_apply]
    exact (MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => E) ξ j).symm
  rw [he]
  exact h

end

/-! ## The affine digit recursion as an identity of measures -/

section

open DivisorPoisson

theorem law_reindex (r : ℕ) (V : ℕ → ℝ) (e : ℕ ≃ ℕ) :
    digitLaw r (V ∘ e) = digitLaw r V := by
  let R := fun ξ : ℕ → Fin (r+1) => ξ ∘ e
  have hp : MeasurePreserving R (digits r) (digits r) := reindex_preserving (oneDigit r) e
  have he : series r (V ∘ e) ∘ R = series r V := by
    funext ξ
    exact e.tsum_eq (fun i => digit r (ξ i) * V i)
  unfold digitLaw
  conv_lhs => arg 2; rw [← hp.map_eq]
  rw [Measure.map_map (measurable_series _ _) hp.measurable, he]

def firstStick (u : ℝ) (V : ℕ → ℝ) : ℕ → ℝ :=
  prepend ((fun i => u * V i), 1-u)

theorem series_prepend (r : ℕ) {V : ℕ → ℝ} (hs : Summable V)
    (u : ℝ) (ξ : ℕ → Fin (r+1)) (j : Fin (r+1)) :
    series r (firstStick u V) (prepend (ξ,j)) = digit r j * (1-u) + u * series r V ξ := by
  let F := fun i => digit r (ξ i) * V i
  have hf : Summable F := by
    apply (hs.abs.mul_left ((r:ℝ) / 2)).of_norm_bounded
    intro i
    unfold F
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_digit _ _) (abs_nonneg _)
  let G := fun i => digit r ((prepend (ξ,j)) i) * firstStick u V i
  have hG (i : ℕ) : G (i+1) = u * F i := by
    simp only [G, firstStick, prepend, F]
    ring
  have hs' : Summable G := (summable_nat_add_iff 1).mp
    (by simp_rw [hG]; exact hf.mul_left u)
  change ∑' i, G i = _
  rw [hs'.tsum_eq_zero_add]
  simp_rw [hG, tsum_mul_left]
  rfl

theorem mass_product_fin (r : ℕ) (s : Set ((ℕ → Fin (r+1)) × Fin (r+1))) (hs : MeasurableSet s) :
    ((digits r).prod (oneDigit r)).real s =
      (∑ j, (digits r).real {ξ | (ξ,j) ∈ s}) / (r+1:ℕ) := by
  have hi : Integrable (s.indicator (1 : ((ℕ → Fin (r+1)) × Fin (r+1)) → ℝ))
      ((digits r).prod (oneDigit r)) := (integrable_const (1:ℝ)).indicator hs
  rw [← integral_indicator_one hs, integral_prod_symm _ hi, oneDigit, integral_smul_measure, integral_count,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, mul_comm, div_eq_mul_inv]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have hm : MeasurableSet {ξ | (ξ,j) ∈ s} := (measurable_id.prodMk measurable_const) hs
  rw [← integral_indicator_one hm]
  apply integral_congr_ae
  filter_upwards with ξ
  simp [Set.indicator_apply]

theorem digitLaw_step {u : ℝ} (hu : 0 < u) {V : ℕ → ℝ} (hs : Summable V) :
    TernaryStep (digitLaw 2 (firstStick u V)) (digitLaw 2 V) u := by
  intro a b _
  let A := Set.Ioc a b
  let S := prepend ⁻¹' (series 2 (firstStick u V) ⁻¹' A)
  have hp : MeasurePreserving prepend ((digits 2).prod (oneDigit 2)) (digits 2) :=
    prepend_preserving (oneDigit 2)
  have hA : MeasurableSet A := measurableSet_Ioc
  have hB := measurable_series 2 (firstStick u V) hA
  have he : (digitLaw 2 (firstStick u V)).real A = ((digits 2).prod (oneDigit 2)).real S := by
    unfold S
    rw [digitLaw, map_measureReal_apply (measurable_series _ _) hA, measureReal_def,
      measureReal_def, hp.measure_preimage hB.nullMeasurableSet]
  let tailMass (c : ℝ) :=
    (digitLaw 2 V).real (Set.Ioc ((a-c)/u) ((b-c)/u))
  have hs' (j : Fin (2+1)) :
      (digits 2).real {ξ | (ξ,j) ∈ S} = tailMass (digit 2 j * (1-u)) := by
    unfold tailMass digitLaw
    rw [map_measureReal_apply (measurable_series _ _) measurableSet_Ioc]
    congr 1
    ext ξ
    simp only [Set.mem_ofPred_eq, S, A, Set.mem_preimage, series_prepend 2 hs, Set.mem_Ioc,
      div_lt_iff₀ hu, le_div_iff₀ hu]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [he, mass_product_fin 2 S (hp.measurable hB)]
  simp_rw [hs']
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  have h₀ : digit 2 0 = -1 := by norm_num [digit]
  have h₁ : digit 2 (Fin.succ (0 : Fin 2)) = 0 := by norm_num [digit]
  have h₂ : digit 2 (Fin.succ (Fin.succ (0 : Fin 1))) = 1 := by norm_num [digit]
  rw [h₀, h₁, h₂, neg_one_mul, zero_mul, one_mul, show (↑(2+1:ℕ) : ℝ) = 3 by norm_num]
  unfold tailMass
  rw [sub_neg_eq_add, sub_neg_eq_add, sub_zero, sub_zero, add_assoc]

end

end BeyondBox.DivisorProfile
