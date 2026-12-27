module

public import BeyondBox.DivisorProfile.DigitLaw

/-!
# A bound for discarded prime factors by their logarithmic weight
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Topology
open scoped Classical

namespace BeyondBox.DivisorProfile

section

open DivisorPoisson

theorem bound_divPos (r : ℕ) {n d : ℕ} {X : ℝ} (hX : 1 < X)
    (hd : d ∈ (n^r).divisors) :
    |divPos r X n d| ≤ (r:ℝ) / 2 * (Real.log n / Real.log X) := by
  have hL := Real.log_pos hX
  have h₁ : 0 ≤ Real.log d := Real.log_natCast_nonneg _
  have h₂ : Real.log d ≤ (r:ℝ) * Real.log n := by
    have h := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd))
      (Nat.dvd_of_mem_divisors hd)
    have hu := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd) : (0:ℝ) < d)
      (show (d:ℝ) ≤ ↑(n^r) by exact_mod_cast h)
    rwa [Nat.cast_pow, Real.log_pow] at hu
  rw [divPos, abs_div, abs_of_pos hL, ← mul_div_assoc, div_le_div_iff_of_pos_right hL, abs_le]
  constructor <;> linarith

theorem divFT_near_one (r : ℕ) {n : ℕ} {X : ℝ} (hn : 0 < n) (hX : 1 < X) (t : ℝ) :
    ‖divFT r X n t - 1‖ ≤ 2 * Real.pi * (|t| * (r / 2 * (Real.log n / Real.log X))) := by
  let S := (n^r).divisors
  have hS : 0 < S.card := tau_pos _ hn
  have hu : (S.card:ℂ)⁻¹ * (∑ _ ∈ S, (1:ℂ)) = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ (by positivity)]
  unfold divFT
  conv_lhs => arg 1; rhs; rw [← hu]
  rw [← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  set C := 2 * Real.pi * (|t| * (r / 2 * (Real.log n / Real.log X)))
  have hh : ∀ d ∈ S, ‖phase (-t*divPos r X n d) - 1‖ ≤ C := by
    intro d hd
    have h := norm_phase_sub_le (-t*divPos r X n d) 0
    rw [show phase 0 = 1 by simp [phase], sub_zero, abs_mul, abs_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (bound_divPos r hX hd) (abs_nonneg t)) (by positivity))
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum hh))
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
  rw [sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

theorem product_transform {n : ℕ} {Q : ℕ → ℕ} (hq : SortedFactors n Q) (r : ℕ)
    (X t : ℝ) {k : ℕ} (hstrict : ∀ i < k, Q (i+1) < Q i) :
    divFT r X (∏ i ∈ range k, Q i) t = ∏ i ∈ range k, letter r (weight X Q i) t := by
  induction k with
  | zero => simp [divFT, divPos, phase]
  | succ k ih =>
    have hc : (∏ i ∈ range k, Q i).Coprime (Q k) := by
      refine Nat.coprime_prod_left_iff.mpr ?_
      intro i hi
      exact hq.coprime (hstrict _ (by have := mem_range.mp hi; omega)) (mem_range.mp hi)
    have hp : 0 < ∏ i ∈ range k, Q i := prod_pos fun i _ => hq.pos i
    rw [prod_range_succ, prod_range_succ, divFT_mul _ _ hp.ne' (hq.pos k).ne' hc,
      ih (fun i hi => hstrict i (by omega)), divFT_prime _ _ (hq.prime (hstrict k (by omega)))]
    rfl

theorem compact_difference (r : ℕ) {n : ℕ} {Q : ℕ → ℕ} {X e z : ℝ}
    {V : ℕ → ℝ} (hq : SortedFactors n Q) (hn : (n:ℝ) ≤ X) (hX : 1 < X)
    (hz : 0 < z) (hze : z ≤ e) (hv : ∀ i, 0 ≤ V i) (hs : HasSum V 1)
    (hready : Ready V e z) (he : PrefixError (weight X Q) V z) (t : ℝ) :
    ‖divFT r X n t - transform (digitLaw r V) t‖ ≤ 4 * Real.pi * |t| * r * e := by
  obtain ⟨k,hk,hgap⟩ := hready
  have hstrict : ∀ i < k, Q (i+1) < Q i :=
    fun i hi => strict_prefix hq hX hz he (hgap i hi)
  obtain ⟨d,hd,hde,hcop,hdw⟩ := prefix_remainder hq hX hn hstrict
  let m := ∏ i ∈ range k, Q i
  have hm : 0 < m := prod_pos fun i _ => hq.pos i
  have heq : divFT r X n t = divFT r X m t * divFT r X d t := by
    rw [hde]
    exact divFT_mul _ _ hm.ne' hd.ne' hcop t
  have hb : Real.log d / Real.log X ≤ e+z := by linarith [he.sum k]
  have hl : ‖divFT r X n t - divFT r X m t‖ ≤
      2 * Real.pi * (|t| * (r / 2 * (e+z))) := by
    rw [heq, ← mul_sub_one, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_divFT_le _ _ _ _)).trans
      ((divFT_near_one r hd hX t).trans ?_)
    gcongr
  have hr := compare_letter_product r hv hs hk he t
  rw [← product_transform hq r X t hstrict] at hr
  rw [← dist_eq_norm] at hl hr ⊢
  refine (dist_triangle _ (divFT r X m t) _).trans ((add_le_add hl hr).trans ?_)
  have h' := mul_le_mul_of_nonneg_left hze
    (show 0 ≤ 2 * Real.pi * |t| * (r:ℝ) by positivity)
  linarith

end

/-! ## Logarithmic coupling implies compact-frequency convergence -/

section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The simultaneous bounds on all finite prefixes are precisely the
nonnegative-series formulation of an ℓ¹ error at most ε. -/
structure FactorCoupling (μ : Measure Ω) (n : ℝ → Ω → ℕ) (V : Ω → ℕ → ℝ) : Prop where
  measurable : ∀ i, Measurable (fun ω => V ω i)
  simplex : ∀ᵐ ω ∂μ, (∀ i, 0 ≤ V ω i) ∧ HasSum (V ω) 1 ∧ StrictAnti (V ω)
  matching : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ X : ℝ in atTop, Risk μ δ (fun ω =>
      ∃ Q, SortedFactors (n X ω) Q ∧ PrefixError (weight X Q) (V ω) ε)

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℝ → Ω → ℕ} {V : Ω → ℕ → ℝ}

theorem FactorCoupling.low (r : ℕ) (hu : UniformInteger μ n) (hc : FactorCoupling μ n V) :
    LowAgreement μ n r (fun ω => transform (digitLaw r (V ω))) := by
  intro k ε hε δ hδ
  let C := 4 * Real.pi * (2:ℝ)^k * r
  let e := ε/(C+1)
  have hC : 0 ≤ C := by unfold C; positivity
  have he : 0 < e := by unfold e; positivity
  have he' : C*e ≤ ε := by
    have h := mul_div_cancel₀ ε (show C+1 ≠ 0 by positivity)
    unfold e
    nlinarith [show 0 < ε/(C+1) by positivity]
  obtain ⟨z,hz,hze,hr⟩ := ready_risk hc.measurable (hc.simplex.mono fun _ h => h.2)
    he (half_pos hδ)
  filter_upwards [eventually_gt_atTop (1:ℝ), hu, hc.matching z hz (δ/2) (half_pos hδ)]
    with X hX huX hmX
  have hp := ((hmX.and hr).and_ae (huX.2.1.and hc.simplex)).enlarge (add_halves δ).le
  suffices h : Risk μ δ (fun ω => ∀ t : ℝ, |t| ≤ 2^k →
      ‖divFT r X (n X ω) t - transform (digitLaw r (V ω)) t‖ ≤ ε) by
    simpa [Risk] using h
  refine hp.mono ?_
  rintro ω ⟨⟨⟨Q,hq,herr⟩,hready⟩,hn,hv,hs,_⟩ t ht
  have hnx : (n X ω : ℝ) ≤ X :=
    (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))
  refine (compact_difference r hq hnx hX hz hze hv hs hready herr t).trans ?_
  refine le_trans ?_ he'
  unfold C
  gcongr

end

end BeyondBox.DivisorProfile
