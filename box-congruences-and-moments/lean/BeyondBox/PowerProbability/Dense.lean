module

public import Mathlib.NumberTheory.Real.Irrational

public import BeyondBox.PowerProbability.Witness
public import BeyondBox.PowerProbability.PrimeCounts

/-!
# Positive lower relative density and uniform approximation at every irrational
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Metric Filter BeyondBox.UniformLittlewood
open scoped Classical

namespace BeyondBox.PowerProbability

def exceptional (x : ℝ) (E : Set UnitAddCircle) (X : ℝ) :=
  (primes X).filter fun p => p • (x : UnitAddCircle) ∈ E

/-- The closed-set upper bound in Vinogradov's theorem for irrational rotations
along all primes. No equidistribution on a prescribed subset is assumed. -/
def Vinogradov : Prop :=
  ∀ x : ℝ, Irrational x → ∀ E : Set UnitAddCircle, IsClosed E →
    ∀ c : ℝ, volume.real E < c → ∀ᶠ X in atTop,
      ((exceptional x E X).card : ℝ) < c * primeCount X

/-- For two primes, fix a single test height before sending `X` to infinity. -/
theorem tiny_miss {p r : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r) (hpr : r ≠ p)
    {u v : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hv : 0 < v) :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ γ, volume.real (miss ({r,p} : Finset ℕ) r Y γ u) < v := by
  obtain ⟨a, C, ha, hC, h⟩ := miss_bound (s := {p}) (by simpa using hp)
    (singleton_nonempty p) hr (by simpa using hpr)
  let z := max 0 (-Real.log (v / C) / (a * u)) + 1
  have hz : 0 ≤ z := by unfold z; exact add_nonneg (le_max_left _ _) zero_le_one
  have hz' : -Real.log (v / C) / (a * u) < z :=
    (le_max_right _ _).trans_lt (lt_add_one _)
  have hY := Real.one_le_exp_iff.mpr hz
  refine ⟨Real.exp z, hY, fun γ => ?_⟩
  have h' := h (Real.exp z) u hY hu hu' γ
  rw [card_singleton, pow_one, Real.log_exp] at h'
  refine h'.trans_lt ((lt_div_iff₀' hC).mp ?_)
  rw [← Real.lt_log_iff_exp_lt (by positivity)]
  linarith [(div_lt_iff₀ (by positivity : 0 < a * u)).mp hz']

private theorem prime_hit {p r : ℕ} {S : Set ℕ} {θ X Y u x : ℝ}
    (hp : p ∈ S) (hr : r ∈ S) (hX : 0 < X) (hY : 0 < Y) (_hθ : 0 < θ)
    (δ : UnitAddCircle) {ℓ : ℕ} (hl : Nat.Prime ℓ) (hlS : ℓ ∈ S)
    (hl' : θ * X < (ℓ : ℝ)) (hlX : (ℓ : ℝ) ≤ X)
    (he : ℓ ∉ exceptional x (miss ({r,p} : Finset ℕ) r Y δ u) X) :
    ∃ n : ℕ, 0 < n ∧ Supported S n ∧ θ * (X * Y) < n * (r : ℝ) ∧
      (n : ℝ) ≤ X * Y ∧ dist (n • (x : UnitAddCircle)) δ < u := by
  have h : ℓ • (x : UnitAddCircle) ∉ miss ({r,p} : Finset ℕ) r Y δ u :=
    fun h => he (mem_filter.mpr ⟨(primes_mem hX.le).mpr ⟨hlX, hl⟩, h⟩)
  change ¬ ∀ m, available ({r,p} : Finset ℕ) r Y m →
    u ≤ dist (m • ℓ • (x : UnitAddCircle)) δ at h
  push Not at h
  obtain ⟨m, ⟨hm, hmS, hmY, hmY'⟩, hd⟩ := h
  have hsub : (↑({r,p} : Finset ℕ) : Set ℕ) ⊆ S := by
    intro a ha
    simp only [mem_coe, mem_insert, mem_singleton] at ha
    exact ha.elim (fun h => h.symm ▸ hr) (fun h => h.symm ▸ hp)
  have hlS' : Supported S ℓ := by simpa only [pow_one] using support_pow hl hlS 1
  refine ⟨m * ℓ, Nat.mul_pos hm hl.pos, supported_mul (support_mono hmS hsub) hlS',
    ?_, ?_, by rw [mul_smul]; exact hd⟩
  · rw [Nat.cast_mul, ← mul_assoc θ, mul_right_comm (m : ℝ), mul_comm ((m:ℝ) * r)]
    exact (mul_lt_mul_of_pos_right hl' hY).trans
      (mul_lt_mul_of_pos_left hmY' (Nat.cast_pos.mpr hl.pos))
  · rw [Nat.cast_mul, mul_comm X]
    exact mul_le_mul hmY hlX (by positivity) hY.le

/-- At each sufficiently large height there is a supported integer of comparable
size for every target. The comparability constant is independent of `x`. -/
theorem dense_witness (hV : Vinogradov) {S : Set ℕ} (hS : positiveShare S) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x : ℝ, Irrational x → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ Q in atTop, ∀ γ : UnitAddCircle, ∃ n : ℕ, 0 < n ∧ Supported S n ∧
        κ * Q < n ∧ (n : ℝ) ≤ Q ∧ dist (n • (x : UnitAddCircle)) γ < ε := by
  obtain ⟨p, r, hp, hr, hpS, hrS, hpr⟩ := share_two hS
  obtain ⟨η, hη, hs⟩ := hS
  obtain ⟨θ, hθ, ht⟩ := small_initial_segment hη
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr.pos
  refine ⟨θ / r, by positivity, ?_⟩
  intro x hx ε hε
  let u := min 1 (ε / 2)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := min_le_left _ _
  obtain ⟨q, hq, hq₁, _⟩ := net_size hu hu'
  obtain ⟨Y, hY, hm⟩ := tiny_miss hp hr hpr hu hu' (half_pos hη)
  have hY' : 0 < Y := zero_lt_one.trans_le hY
  have hf : ∀ᶠ X in atTop, ∀ k ∈ range q,
      ((exceptional x (miss ({r,p} : Finset ℕ) r Y (grid q k) u) X).card : ℝ) <
        η / 2 * primeCount X := by
    exact (eventually_all_finset _).mpr fun k _ =>
      hV x hx _ (miss_closed _ _ _ _ _) _ (hm _)
  have hd : Tendsto (fun Q : ℝ => Q / Y) atTop atTop :=
    tendsto_id.atTop_div_const hY'
  filter_upwards [hd.eventually hf, hd.eventually ht, hd.eventually hs,
    hd.eventually (eventually_gt_atTop 0)] with Q hf ht hs hX
  intro γ
  obtain ⟨k, hk, hk'⟩ := grid_net hq γ
  obtain ⟨ℓ, hl, hlS, hl', hlX, he⟩ := select_prime hX.le hθ hs ht _ (hf k hk)
  obtain ⟨n, hn, hnS, hn₁, hn₂, hn₃⟩ := prime_hit hpS hrS hX hY' hθ _
    hl hlS hl' hlX he
  rw [div_mul_cancel₀ _ hY'.ne'] at hn₁ hn₂
  refine ⟨n, hn, hnS, ?_, hn₂, ?_⟩
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hr']
    exact hn₁
  · refine (dist_triangle _ (grid q k) _).trans_lt ?_
    rw [dist_comm (grid q k)]
    linarith [show u ≤ ε / 2 from min_le_right _ _]

/-- Evaluate the mixed estimate via one supported witness. -/
theorem U_of_witness {S : Set ℕ} {n : ℕ} {x γ κ Q ε : ℝ}
    (hκ : 0 < κ) (hε : 0 < ε) (hn : 0 < n) (hnS : Supported S n)
    (hn' : κ * Q < n) (hnQ : (n : ℝ) ≤ Q)
    (hd : dist (n • (x : UnitAddCircle)) (γ : UnitAddCircle) < ε) :
    U S Q x γ ≤ ε / κ := by
  refine (U_le hn hnQ).trans ?_
  rw [weight_eq_inv hn hnS, AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul,
    ← dist_eq_norm, ← div_eq_mul_inv]
  have hQ := (Nat.cast_pos.mpr hn).trans_le hnQ
  calc
    _ ≤ Q / n * ε := mul_le_mul_of_nonneg_left hd.le (by positivity)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hκ]
      linarith [mul_lt_mul_of_pos_right hn' hε]

open scoped Topology

theorem dense_irrational (hV : Vinogradov) {S : Set ℕ} (hS : positiveShare S)
    {x : ℝ} (hx : Irrational x) :
    Tendsto (fun Q => Worst S Q x) atTop (𝓝 0) := by
  obtain ⟨κ, hκ, h⟩ := dense_witness hV hS
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h x hx (κ * ε / 2) (by positivity), eventually_ge_atTop 0] with Q hQ h₀
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Worst_nonneg h₀)]
  refine lt_of_le_of_lt (b := (κ * ε / 2) / κ) (Worst_le fun γ => ?_) ?_
  · obtain ⟨n, hn, hs, h₁, h₂, hd⟩ := hQ (γ : UnitAddCircle)
    exact U_of_witness hκ (by positivity) hn hs h₁ h₂ hd
  · rw [div_lt_iff₀ hκ]
    nlinarith

theorem rational_eventual (S : Set ℕ) {x : ℝ} (hx : ¬ Irrational x) :
    ∀ᶠ Q in atTop, U S Q x 0 = 0 := by
  obtain ⟨q, rfl⟩ := exists_rat_of_not_irrational hx
  filter_upwards [eventually_ge_atTop (q.den : ℝ)] with Q hQ
  refine le_antisymm ((U_le q.pos hQ).trans ?_) (U_nonneg ((Nat.cast_nonneg _).trans hQ))
  have hd : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.pos
  have hz : (((q.den : ℝ) * (q : ℝ) - 0 : ℝ) : UnitAddCircle) = 0 := by
    rw [Rat.cast_def, mul_div_cancel₀ _ hd.ne', sub_zero, AddCircle.coe_eq_zero_iff]
    exact ⟨q.num, by simp⟩
  rw [hz, norm_zero, mul_zero]

theorem dense_homogeneous (hV : Vinogradov) {S : Set ℕ} (hS : positiveShare S) (x : ℝ) :
    Tendsto (fun Q => U S Q x 0) atTop (𝓝 0) := by
  by_cases hx : Irrational x
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (dense_irrational hV hS hx)
      ((eventually_ge_atTop 0).mono fun _ hQ => U_nonneg hQ)
      ((eventually_ge_atTop 1).mono fun _ hQ => U_le_Worst hQ)
  · exact tendsto_const_nhds.congr' ((rational_eventual S hx).mono fun _ e => e.symm)

end BeyondBox.PowerProbability
