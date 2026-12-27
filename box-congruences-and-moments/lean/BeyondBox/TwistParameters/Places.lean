module

public import BeyondBox.TwistParameters.Green

/-!
# Passing from local duplication limits to the archimedean and finite correction
-/

@[expose] public section

noncomputable section

open Finset Real Filter Topology
open scoped Classical

namespace BeyondBox.TwistParameters

namespace Green

variable {W : Type*} [Fintype W]

/-- A finite set of places includes the real place. For the input log norms
one may take a single nonzero slope, equal to the degree at the real place.
The left hand limit is the initial global canonical-height input. -/
theorem canonical {h m x C : ℝ} (A u : W → ℕ → ℝ) (initial slope : W → ℝ)
    (hi : ∀ w, A w 0 = initial w + slope w * x)
    (hm : ∑ w, slope w = m)
    (he : ∀ w k, A w (k+1) = 4 * A w k + u w k)
    (hb : ∀ w k, |u w k| ≤ C)
    (ht : Tendsto (fun k : ℕ => ((1:ℝ)/4)^k * (∑ w, A w k)) atTop (𝓝 (2*h))) :
    2*h = m*x + ∑ w, potential (initial w) (u w) := by
  have hl : Tendsto (fun k : ℕ => ((1:ℝ)/4)^k * (∑ w, A w k)) atTop
      (𝓝 (∑ w, potential (A w 0) (u w))) := by
    simp_rw [mul_sum]
    exact tendsto_finsetSum _ fun w _ => limit (A w) (u w) (he w) (hb w)
  rw [tendsto_nhds_unique ht hl]
  simp_rw [hi, scale, sum_add_distrib, ← sum_mul, hm]

def correction (initial : W → ℝ) (u : W → ℕ → ℝ) :=
  ∑ w, potential (initial w) (u w)

lemma bounded {C : ℝ} {x : W → ℝ} {u : W → ℕ → ℝ}
    (hx : ∀ w, |x w| ≤ C) (hu : ∀ w k, |u w k| ≤ C) :
    |correction x u| ≤ Fintype.card W * (C+C/3) := by
  unfold correction
  apply (abs_sum_le_sum_abs _ _).trans
  have h (w : W) : |potential (x w) (u w)| ≤ C + C/3 := by
    have h1 := bound (x w) (hu w)
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [(abs_le.mp (hx w)).1, (abs_le.mp (hx w)).2]
  simpa only [card_univ, nsmul_eq_mul] using sum_le_card_nsmul univ (fun w => |potential (x w) (u w)|)
    (C+C/3) (fun w _ => h w)

/-- A common cell diameter at most L⁻¹ controls the whole correction. -/
theorem sampled {C a d θ L : ℝ} {x y : W → ℝ} {u v : W → ℕ → ℝ}
    (hC : 0 ≤ C) (hd : 0 ≤ d) (hdL : d ≤ L⁻¹)
    (ha : 1 ≤ a) (ht : 0 < θ) (hu : θ ≤ 1) (hq : a ^ θ < 4)
    (hi : ∀ w, |x w - y w| ≤ C) (hi' : ∀ w, |x w - y w| ≤ C*d)
    (hb : ∀ w k, |u w k| ≤ C) (hb' : ∀ w k, |v w k| ≤ C)
    (hg : ∀ w k, |u w k - v w k| ≤ C)
    (hl : ∀ w k, |u w k - v w k| ≤ C * (a^k*d)) :
    |correction x u - correction y v| ≤
      (Fintype.card W * (C + (C/4) * (1-a^θ/4)⁻¹)) * L ^ (-θ) := by
  let B := C + (C/4) * (1-a^θ/4)⁻¹
  have h0 : 0 < 1-a^θ/4 := by linarith
  have hB : 0 ≤ B := by unfold B; positivity
  have hd' : d^θ ≤ L ^ (-θ) := by
    rw [Real.rpow_neg_eq_inv_rpow]
    exact Real.rpow_le_rpow hd hdL ht.le
  unfold correction
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (B*d^θ) (fun w _ =>
    holder hC hd ha ht hu hq (hi w) (hi' w) (hb w) (hb' w) (hg w) (hl w))).trans ?_
  rw [card_univ, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hd' (mul_nonneg (Nat.cast_nonneg _) hB)

end Green

end BeyondBox.TwistParameters
