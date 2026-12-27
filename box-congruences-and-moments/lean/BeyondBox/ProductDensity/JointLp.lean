module

public import BeyondBox.ProductDensity.Bands
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Hölder exponents and the rescaled annulus
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Classical

namespace BeyondBox.ProductDensity

open scoped Pointwise

/-- The rate gap admits conjugate exponents with slack on both sides. -/
theorem choose_conjugates {h₁ h₂ χ₁ χ₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hc₁ : 0 < χ₁) (hc₂ : 0 < χ₂) (h : 1 < h₁ / χ₁ + h₂ / χ₂) :
    ∃ p q : ℝ, p.HolderConjugate q ∧ χ₁ < p * h₁ ∧ χ₂ < q * h₂ := by
  have hsep : max 0 (1 - h₂ / χ₂) < min 1 (h₁ / χ₁) := by
    have h₁' := div_pos hh₁ hc₁
    have h₂' := div_pos hh₂ hc₂
    exact max_lt (lt_min zero_lt_one h₁') (lt_min (by linarith) (by linarith))
  obtain ⟨θ, hθ, hθ'⟩ := exists_between hsep
  obtain ⟨h₀, hL⟩ := max_lt_iff.mp hθ
  obtain ⟨h₁θ, hU⟩ := lt_min_iff.mp hθ'
  refine ⟨θ⁻¹, (1-θ)⁻¹, Real.HolderConjugate.inv_one_sub_inv h₀ h₁θ, ?_, ?_⟩
  · rw [lt_inv_mul_iff₀ h₀]
    exact (lt_div_iff₀ hc₁).mp hU
  · rw [lt_inv_mul_iff₀ (sub_pos.mpr h₁θ)]
    exact (lt_div_iff₀ hc₂).mp (by linarith)

def annulus (m : ℕ) (R : ℝ) : Set (Fin m → ℝ) := univ.pi (fun _ ↦ freq R)

def prodFreq (m : ℕ) (R : ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ : Fin m ↦ volume.restrict (freq R))

instance (m : ℕ) (R : ℝ) : IsFiniteMeasure (prodFreq m R) := by
  unfold prodFreq
  infer_instance

theorem prodFreq_eq (m : ℕ) (R : ℝ) : prodFreq m R = volume.restrict (annulus m R) :=
  (Measure.restrict_pi_pi (fun _ : Fin m ↦ (volume : Measure ℝ)) (fun _ ↦ freq R)).symm

theorem smul_annulus (m : ℕ) (R : ℝ) {t : ℝ} (ht : t ≠ 0) :
    t • annulus m R = annulus m (|t| * R) := by
  ext ξ
  rw [mem_smul_set_iff_inv_smul_mem₀ ht]
  simp only [annulus, Set.mem_pi, mem_univ, forall_true_left, freq, mem_ofPred_eq, Pi.smul_apply,
    smul_eq_mul, abs_mul, abs_inv]
  have h := abs_pos.mpr ht
  simp only [le_inv_mul_iff₀ h, inv_mul_le_iff₀ h, mul_left_comm |t| (2:ℝ)]

/-- Exact Jacobian on the full frequency box, including negative directions. -/
theorem scaled_integral {m : ℕ} (R : ℝ) {t : ℝ} (ht : t ≠ 0) (g : (Fin m → ℝ) → ℝ) :
    (∫ ξ, g (t • ξ) ∂prodFreq m R) =
      |t|⁻¹ ^ m * ∫ ξ, g ξ ∂prodFreq m (|t| * R) := by
  rw [prodFreq_eq, prodFreq_eq, Measure.setIntegral_comp_smul volume g _ ht, smul_annulus _ _ ht,
    smul_eq_mul, abs_inv, abs_pow, inv_pow, Module.finrank_pi, Fintype.card_fin]

def directions (A : ℕ) : Set ℝ := {t | |t| ≤ A ∧ 1 ≤ (A:ℝ) * |t|}

theorem cover_directions {t : ℝ} (ht : t ≠ 0) : ∃ A : ℕ, t ∈ directions A := by
  obtain ⟨A, hA⟩ := exists_nat_gt (max |t| |t|⁻¹)
  exact ⟨A, (le_max_left _ _).trans hA.le,
    (inv_le_iff_one_le_mul₀ (abs_pos.mpr ht)).mp ((le_max_right _ _).trans hA.le)⟩

theorem lower_scaled_radius {t R D : ℝ} {A : ℕ} (ht : t ∈ directions A)
    (hD : 0 ≤ D) (hR : A * D ≤ R) : D ≤ |t| * R := by
  calc
    _ ≤ (A * |t|) * D := le_mul_of_one_le_left hD ht.2
    _ = |t| * (A * D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hR (abs_nonneg _)

def PowerBound {m : ℕ} (g : (Fin m → ℝ) → ℝ) (p : ℝ) : Prop :=
  ∀ᶠ R : ℝ in atTop, (∫ ξ, g ξ ^ p ∂prodFreq m R) ≤ R ^ (-10 * p)

/-- The second factor has norm at most one, uniformly on each compact direction range. -/
theorem scaled_le_one {m : ℕ} {g : (Fin m → ℝ) → ℝ} {q : ℝ}
    (hq : 1 < q) (hg : PowerBound g q) (A : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ t ∈ directions A,
      (∫ ξ, g (t • ξ) ^ q ∂prodFreq m R) ≤ 1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hg
  filter_upwards [eventually_ge_atTop ((A:ℝ) * max 1 N),
    eventually_ge_atTop ((A:ℝ) * (A:ℝ) ^ m)] with R hR hR' t ht
  have ht₀ : t ≠ 0 := by
    rintro rfl
    have h := ht.2
    norm_num at h
  have hp := abs_pos.mpr ht₀
  have hl := lower_scaled_radius ht (show 0 ≤ max 1 N by exact le_max_of_le_left zero_le_one) hR
  have h₁ := (le_max_left _ _).trans hl
  have hi : |t|⁻¹ ≤ A := (inv_le_iff_one_le_mul₀ hp).mpr ht.2
  have hl' : |t|⁻¹ ^ m ≤ |t| * R :=
    (pow_le_pow_left₀ (by positivity) hi m).trans (lower_scaled_radius ht (by positivity) hR')
  rw [scaled_integral R ht₀ (fun ξ ↦ g ξ ^ q)]
  refine (mul_le_mul_of_nonneg_left (hN _ ((le_max_right _ _).trans hl))
    (pow_nonneg (inv_nonneg.mpr hp.le) m)).trans ?_
  calc
    _ ≤ (|t| * R) * (|t| * R) ^ (-1 : ℝ) :=
      mul_le_mul hl' (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith))
        (Real.rpow_nonneg (zero_le_one.trans h₁) _) (zero_le_one.trans h₁)
    _ = 1 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ (zero_lt_one.trans_le h₁).ne']

/-- Hölder and the rescaling yield a summable moment with a common scale cutoff.
The full second decay factor is more than is needed for this step. -/
theorem joint_bound {m : ℕ} {f g : (Fin m → ℝ) → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf : PowerBound f p) (hg : PowerBound g q)
    (hmf : Measurable f) (hmg : Measurable g)
    (hbf : ∀ ξ, f ξ ∈ Icc (0:ℝ) 1) (hbg : ∀ ξ, g ξ ∈ Icc (0:ℝ) 1) (A : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ t ∈ directions A,
      (∫ ξ, f ξ * g (t • ξ) ∂prodFreq m R) ≤ R⁻¹ ^ 8 := by
  filter_upwards [eventually_ge_atTop (1:ℝ), hf,
    scaled_le_one (Real.holderConjugate_iff.mp hpq.symm).1 hg A] with R hR h₁ h₂ t ht
  have hs : Measurable fun ξ : Fin m → ℝ ↦ g (t • ξ) :=
    hmg.comp (show Measurable (fun ξ : Fin m → ℝ ↦ t • ξ) by fun_prop)
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have hr := zero_lt_one.trans_le hR
  refine (integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun ξ ↦ (hbf ξ).1) (ae_of_all _ fun ξ ↦ (hbg (t • ξ)).1)
    (MemLp.of_bound hmf.aestronglyMeasurable 1 ?_)
    (MemLp.of_bound hs.aestronglyMeasurable 1 ?_)).trans ?_
  · refine ae_of_all _ fun ξ ↦ ?_
    rw [Real.norm_of_nonneg (hbf ξ).1]
    exact (hbf ξ).2
  · refine ae_of_all _ fun ξ ↦ ?_
    rw [Real.norm_of_nonneg (hbg _).1]
    exact (hbg _).2
  have hi : 0 ≤ ∫ ξ, f ξ ^ p ∂prodFreq m R :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (hbf _).1 _
  have hj : 0 ≤ ∫ ξ, g (t • ξ) ^ q ∂prodFreq m R :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (hbg _).1 _
  refine (mul_le_mul (Real.rpow_le_rpow hi h₁ (by positivity))
    (Real.rpow_le_rpow hj (h₂ t ht) (by positivity)) (by positivity) (by positivity)).trans ?_
  rw [Real.one_rpow, mul_one, ← Real.rpow_mul hr.le,
    show (-10 : ℝ) * p * (1 / p) = -10 by field_simp, inv_pow,
    ← Real.rpow_natCast, ← Real.rpow_neg hr.le]
  exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)

end BeyondBox.ProductDensity
