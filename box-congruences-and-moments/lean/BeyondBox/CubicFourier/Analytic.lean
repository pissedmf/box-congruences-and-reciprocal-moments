module

public import BeyondBox.CubicFourier.Scales

/-!
# Scale estimates for the zero mode and Schwartz weights
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

variable {H m κ l p q M : ℝ}

theorem zero_saving (hH : 1 ≤ H) (hm : 0 < m) (hm' : m ≤ H ^ l) (hl : l < 1 / 100)
    (hp : low H ≤ p) (hp' : p ≤ 2 * H ^ (3 / 4 : ℝ)) :
    Real.sqrt p ≤ p * (zeroDelta H ^ 2) ^ 2 ∧ 1 ≤ p * (zeroDelta H ^ 2) ^ 2 ∧
    p ≤ 2 * (H / m) * (zeroDelta H ^ 2) ^ 2 := by
  have h : 0 < H := by linarith
  unfold low at hp
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have ht : (zeroDelta H ^ 2) ^ 2 = H ^ (-1 / 8 : ℝ) := by
    unfold zeroDelta
    rw [sq, sq, ← Real.rpow_add h, ← Real.rpow_add h]
    norm_num
  rw [ht]
  have hsq : 1 ≤ p * (H ^ (-1 / 8 : ℝ)) ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (sq_nonneg _))
    rw [sq, ← Real.rpow_add h, ← Real.rpow_add h]
    exact Real.one_le_rpow hH (by norm_num)
  refine ⟨Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩, ?_, ?_⟩
  · calc
      _ ≤ p * (p * (H ^ (-1 / 8 : ℝ)) ^ 2) := le_mul_of_one_le_right hp0.le hsq
      _ = _ := by ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (by positivity))
    rw [← Real.rpow_add h]
    exact Real.one_le_rpow hH (by norm_num)
  · apply le_of_mul_le_mul_right _ hm
    calc
      _ ≤ 2 * H ^ (3 / 4 : ℝ) * H ^ l := by gcongr
      _ = 2 * H ^ (3 / 4 + l) := by rw [Real.rpow_add h, mul_assoc]
      _ ≤ 2 * H ^ (1 + -1 / 8 : ℝ) := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH (by linarith))
          (by norm_num)
      _ = _ := by rw [Real.rpow_add h, Real.rpow_one]; field_simp

theorem riemann_saving (hH : 1 ≤ H) (hm' : m ≤ H ^ l)
    (hl : l < 1 / 100) (hM : 0 ≤ M) : M / (H / m) ≤ M * H ^ (-l) := by
  have h : 0 < H := by linarith
  rw [div_div_eq_mul_div, div_le_iff₀ h, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hM
  refine hm'.trans ?_
  conv_rhs => rhs; rw [← Real.rpow_one H]
  rw [← Real.rpow_add h]
  exact Real.rpow_le_rpow_of_exponent_le hH (by linarith)

theorem bandwidth (hH : 1 ≤ H) (_hm : 0 < m) (hm' : m ≤ H ^ l)
    (hq : 0 < q) (hq' : q ≤ 8 * H ^ κ) :
    m * q ^ 2 ≤ 64 * band H κ l * H ^ 3 := by
  have h : 0 < H := by linarith
  unfold band
  calc
    _ ≤ H ^ l * (8 * H ^ κ) ^ 2 := by gcongr
    _ = 64 * H ^ (l + (κ + κ)) := by rw [Real.rpow_add h, Real.rpow_add h]; ring
    _ = _ := by
      rw [show l + (κ + κ) = 2 * κ - 3 + l + (3 : ℕ) by push_cast; ring,
        Real.rpow_add h, Real.rpow_natCast]
      ring

/-- Schwartz decay of order two at the actual Poisson argument is enough,
including the entire range of nonunit frequencies. -/
theorem schwartz {B : ℝ} (hH : 0 < H) (hm : 0 < m) (hq : 0 < q) (hB : 0 < B)
    (hband : m * q ^ 2 ≤ 64 * B * H ^ 3)
    (n : ℕ) (w : ℂ) (hw : ‖w‖ * (1 + (n + 1 : ℝ) * H ^ 3 / (m * q ^ 2)) ^ 2 ≤ M) :
    ‖w‖ ≤ (4096 * M) * B ^ 2 * decay B n := by
  let t := (n + 1 : ℝ) * H ^ 3 / (m * q ^ 2)
  have ht : (n + 1 : ℝ) ≤ 64 * B * t := by
    apply le_of_mul_le_mul_right _ (show 0 < m * q ^ 2 by positivity)
    calc
      _ ≤ (n + 1 : ℝ) * (64 * B * H ^ 3) := by gcongr
      _ = _ := by unfold t; field_simp
  have h1 : B + n + 1 ≤ 64 * B * (1 + t) := by linarith
  have h2 : (B + n) * (B + n + 1) ≤ (64 * B * (1 + t)) ^ 2 := by
    rw [sq]
    exact mul_le_mul (by linarith) h1 (by positivity) (by linarith)
  unfold decay
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖w‖ * (64 * B * (1 + t)) ^ 2 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = 4096 * (‖w‖ * (1 + t) ^ 2) * B ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num)) (sq_nonneg _)

end BeyondBox.CubicFourier

namespace BeyondBox.CubicFourier

open Filter Topology

/-- Poisson summation and two ordinary smooth-weight estimates. Here Z is the
zero Fourier mode without its weight and R is the unweighted root-free average. -/
structure Spectrum (H m q c M A : ℝ) (Z R : ℂ) (f : Bool → ℕ → ℂ) where
  main : ℂ
  hat : Bool → ℕ → ℂ
  bound : ‖main‖ ≤ M
  smooth : ∀ s n, ‖hat s n‖ * (1 + ((n : ℝ) + 1) * H ^ 3 / (m * q ^ 2)) ^ 2 ≤ M
  riemann : ‖main * R - c‖ ≤ M / (H / m)
  poisson : Tendsto (fun N => main * Z + ((∑ n ∈ range N, hat true n * f true n) +
    ∑ n ∈ range N, hat false n * f false n)) atTop (𝓝 (A : ℂ))

def totalCost (M C U : ℝ) := M * (U + 1) + 10 * (4096 * M) * C

theorem totalCost_pos {M C U : ℝ} (hM : 0 < M) (hC : 0 ≤ C) (hU : 0 ≤ U) :
    0 < totalCost M C U := by unfold totalCost; positivity

variable {H κ l m q c M A C U : ℝ} {Z R : ℂ} {f : Bool → ℕ → ℂ}

/-- The band choice is controlled by the interval for q. When the bandwidth
is already small the extra square-prime estimate disappears. -/
theorem spectrum_error {hard : Bool}
    (hH : 1 ≤ H) (hm : 0 < m) (hm' : m ≤ H ^ l) (hq : 0 < q) (hq' : q ≤ 8 * H ^ κ)
    (hl : 0 < l) (hu : l < 1 / 100)
    (hh : hard = true → 3 / 2 < κ ∧ 5 * l < 25 / 8 - 2 * κ)
    (he : hard = false → 2 * l ≤ 3 - 2 * κ)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hU : 0 ≤ U) (P : Spectrum H m q c M A Z R f)
    (hz : ‖Z - R‖ ≤ U * zeroDelta H)
    (ht : ∀ s n, ‖f s n‖ ≤ C)
    (hg : hard = true → ∀ s, ∀ n : ℕ, (n : ℝ) + 1 < low H → ‖f s n‖ ≤ C * delta H l) :
    |A - c| ≤ totalCost M C U * H ^ (-l) := by
  have h : 0 < H := by linarith
  have hB : 0 < band H κ l := by unfold band; positivity
  have hdec (s n) := schwartz h hm hq hB (bandwidth hH hm hm' hq hq') n _ (P.smooth s n)
  have hz' : ‖P.main * Z - (c : ℂ)‖ ≤ M * (U + 1) * H ^ (-l) := by
    have hd : zeroDelta H ≤ H ^ (-l) :=
      Real.rpow_le_rpow_of_exponent_le hH (by linarith : (-1 / 32 : ℝ) ≤ -l)
    have h1 := (norm_mul_le P.main (Z - R)).trans
      (mul_le_mul P.bound (hz.trans (mul_le_mul_of_nonneg_left hd hU)) (norm_nonneg _) hM)
    have h2 := P.riemann.trans (riemann_saving hH hm' hu hM)
    rw [show P.main * Z - (c : ℂ) = P.main * (Z - R) + (P.main * R - c) by ring]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  let E := 5 * (4096 * M) * C * H ^ (-l)
  have hf (s) (N : ℕ) : ‖∑ n ∈ range N, P.hat s n * f s n‖ ≤ E := by
    cases hard with
    | false =>
      have hb : band H κ l ≤ H ^ (-l) :=
        Real.rpow_le_rpow_of_exponent_le hH (by linarith [he rfl] : 2 * κ - 3 + l ≤ -l)
      refine (flat_sum hB (by positivity) hC _ _ (hdec s) (ht s) N).trans ?_
      refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
      unfold E
      nlinarith [show 0 ≤ 4096 * M * C * H ^ (-l) by positivity]
    | true =>
      obtain ⟨hB',hp,ha,hb,_⟩ := band_saving hH (hh rfl).1 hl hu (hh rfl).2
      have hd : 0 ≤ delta H l := by unfold delta; positivity
      refine (nonzero_sum hB' hp (by positivity) hC hd _ _ (hdec s) (ht s) (hg rfl s) N).trans ?_
      refine (mul_le_mul_of_nonneg_left (add_le_add ha (mul_le_mul_of_nonneg_left hb
        (by norm_num : (0 : ℝ) ≤ 4))) (by positivity)).trans_eq ?_
      unfold E
      ring
  have hsum := poisson_limit _ _ P.poisson hz' (hf true) (hf false)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hsum
  exact hsum.trans_eq (by unfold E totalCost; ring)

end BeyondBox.CubicFourier
