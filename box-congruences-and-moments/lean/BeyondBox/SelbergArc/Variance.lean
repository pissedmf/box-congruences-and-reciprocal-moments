module

public import BeyondBox.SelbergArc.UniformScale
public import BeyondBox.FrequencyWeights.Integrated

/-!
# From the second frequency moment to the direct variance bound
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SelbergArc

open Filter Real Pairs.Size Pairs.Variance MovingDimension FrequencyWeights

variable {ι : Type*} {s : ℕ → Finset ι} {ξ : ι → ℝ} {μ c : ℝ}

private theorem envelope_mean (s : Finset ι) (ξ : ι → ℝ) (M : ℕ) (σ u p : ℝ) :
    avg (envelope s ξ M σ u p) = σ * ((s.card:ℝ)/(M+1)) := by
  unfold envelope poly
  rw [avg_add (good_const _) (good_series ..), avg_const, avg_series, add_zero]

/-- The centering remains exact with arbitrary measurable endpoint choices.
Letting the degree of the two polynomials grow removes the endpoint error. -/
theorem Between.mean {s : Finset ι} {ξ : ι → ℝ} {u p : ℝ} {F : ℝ → ℝ}
    (hF : Between s ξ u p F) (hg : Good F) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    avg F = s.card*p := by
  by_contra hne
  have ha := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨M,hM⟩ := exists_nat_gt ((s.card:ℝ)/|avg F-s.card*p|)
  have hd := hg.sub (good_const ((s.card:ℝ)*p))
  have hl := avg_mono (good_envelope s ξ M (-1) u p) hd (fun y => (hF.bounds hp hp1 M y).1)
  have hu := avg_mono hd (good_envelope s ξ M 1 u p) (fun y => (hF.bounds hp hp1 M y).2)
  rw [envelope_mean, neg_one_mul, avg_sub hg (good_const _), avg_const] at hl
  rw [envelope_mean, one_mul, avg_sub hg (good_const _), avg_const] at hu
  have hb := (le_div_iff₀ (by positivity : 0 < (M:ℝ)+1)).mp (abs_le.mpr ⟨hl,hu⟩)
  have hm := (div_lt_iff₀ ha).mp hM
  linarith

theorem intervalCount_avg (s : Finset ι) (ξ : ι → ℝ) {a b p : ℝ} {J : Set ℝ}
    (hp : 0 < p) (hl : Set.Ioo a b ⊆ J) (hu : J ⊆ Set.Icc a b)
    (hab : a < b) (hq : (b-a)*p ≤ 1) :
    avg (fun y => intervalCount s ξ y p J) = s.card*((b-a)*p) :=
  (intervalCount_between s ξ hp hl hu).mean (good_intervalCount s ξ hp hl hu)
    (mul_nonneg (sub_nonneg.mpr hab.le) hp.le) hq

/-- The second absolute frequency moment on all prefixes in B08. -/
def SecondMoment (s : ℕ → Finset ι) (ξ : ι → ℝ) (μ : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1/μ → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ m ∈ segmentN (N^6),
      ∑ h ∈ segmentN m, ‖∑ i ∈ s N, (Real.fourierChar ((h:ℝ)*ξ i) : ℂ)‖^2 ≤
        C*(N:ℝ)^ε*((N:ℝ)^2*m + (N:ℝ)^(4-4*θ)*(m:ℝ)^(2-2*θ))

private theorem absorb_variance {A C L R n p θ ε : ℝ}
    (hc : 0 < C) (hn : 1 ≤ n) (he : 0 < ε) (hp : 1/n^2 ≤ p)
    (hl : 0 ≤ L) (hu : L ≤ A*n^2) (hr : 1+R ≤ 7*n^(ε/2)) :
    16*((L/n^2)^2 + (1+2*R) *
      (C*n^(ε/2)*n^2*p + C*n^(ε/2)*n^(4-4*θ)*p^(2*θ))) ≤
      (16*(A^2+14*C))*n^ε*(n^2*p + n^(4-4*θ)*p^(2*θ)) := by
  have hn' := zero_lt_one.trans_le hn
  have hp' : 0 < p := (by positivity : 0 < 1/n^2).trans_le hp
  let B := n^2*p + n^(4-4*θ)*p^(2*θ)
  have hB : 1 ≤ B := by
    unfold B
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < n^2)).mp hp
  have hcut : (L/n^2)^2 ≤ A^2*n^ε*B := by
    have hc' := (div_le_iff₀ (by positivity : 0 < n^2)).mpr hu
    have hb := mul_le_mul_of_nonneg_left (one_le_rpow hn he.le) (sq_nonneg A)
    rw [mul_one] at hb
    exact (pow_le_pow_left₀ (by positivity) hc' 2).trans
      (hb.trans (le_mul_of_one_le_right (by positivity) hB))

  have hfee : 1+2*R ≤ 14*n^(ε/2) := by linarith
  have hpow : n^ε = n^(ε/2)*n^(ε/2) := by rw [← rpow_add hn', add_halves]
  calc
    _ ≤ 16*(A^2*n^ε*B + 14*n^(ε/2) *
          (C*n^(ε/2)*n^2*p + C*n^(ε/2)*n^(4-4*θ)*p^(2*θ))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hcut (mul_le_mul_of_nonneg_right hfee (by positivity))) (by norm_num)
    _ = _ := by
      unfold B
      rw [hpow]
      ring

/-- Both endpoint conventions satisfy the full direct second-moment bound.
The quadratic growth condition is needed only as an upper bound here. -/
theorem SecondMoment.intervals (h : SecondMoment s ξ μ) (hμ : 2 ≤ μ)
    (hc : 0 < c) (hs : Growth s c)
    {θ ε : ℝ} (hθ : 0 < θ) (ht : θ < 1/μ) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, ∀ u p : ℝ, 1/(N:ℝ)^2 ≤ p → p ≤ 1 →
      ∀ F : ℝ → ℝ, Between (s N) ξ u p F → Good F →
        avg (fun y => (F y - (s N).card*p)^2) ≤
          D*(N:ℝ)^ε*((N:ℝ)^2*p + (N:ℝ)^(4-4*θ)*p^(2*θ)) := by
  obtain ⟨C,hC,hC'⟩ := h θ hθ ht (ε/2) (half_pos he)
  have hθ1 : θ ≤ 1 := ht.le.trans ((div_le_one (by linarith)).mpr (by linarith))
  refine ⟨16*(((1+1/2)*c)^2 + 14*C), by positivity, ?_⟩
  filter_upwards [hC', hs.eventually_bounds hc (by norm_num : (0:ℝ) < 1/2),
      harmonic_small (half_pos he), eventually_gt_atTop 0] with N hsum hl hR hn u p hp hp1 F hF hg
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hb : 1/((N^2:ℕ):ℝ) ≤ p := by simpa only [Nat.cast_pow] using hp
  have hbound := variance_between_of_prefix hF hg (pow_pos hn 2) hb hp1
    (by positivity : 0 ≤ C*(N:ℝ)^(ε/2)*(N:ℝ)^2)
    (by positivity : 0 ≤ C*(N:ℝ)^(ε/2)*(N:ℝ)^(4-4*θ)) hθ.le hθ1
    (fun m hm => (hsum m (seg.mpr ⟨(seg.mp hm).1, (seg.mp hm).2.trans
      (Nat.pow_le_pow_right hn (by decide : 2 ≤ 6))⟩)).trans_eq (by ring))
  rw [Nat.cast_pow] at hbound
  exact hbound.trans (absorb_variance hC hn' he hp (by positivity) hl.2 hR)

/-- The direct variance bound applies to all positive dilates of any bounded
interval, with the exact mean and no loss for endpoint multiplicity. -/
theorem SecondMoment.scaled (h : SecondMoment s ξ μ) (hμ : 2 ≤ μ)
    (hc : 0 < c) (hs : Growth s c) {θ ε : ℝ}
    (hθ : 0 < θ) (ht : θ < 1/μ) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, ∀ a b p : ℝ, 0 < p →
      1/(N:ℝ)^2 ≤ (b-a)*p → (b-a)*p ≤ 1 →
      ∀ J : Set ℝ, Set.Ioo a b ⊆ J → J ⊆ Set.Icc a b →
        moment (fun y => intervalCount (s N) ξ y p J) ((s N).card*((b-a)*p)) ≤
          D*(N:ℝ)^ε*((N:ℝ)^2*((b-a)*p) + (N:ℝ)^(4-4*θ)*((b-a)*p)^(2*θ)) := by
  obtain ⟨D,hD,hD'⟩ := h.intervals hμ hc hs hθ ht he
  refine ⟨D,hD,?_⟩
  filter_upwards [hD'] with N hN a b p hp hq hq' J hl hu
  exact hN (a*p) ((b-a)*p) hq hq' _ (intervalCount_between _ _ hp hl hu)
    (good_intervalCount _ _ hp hl hu)

theorem SecondMoment.variance (h : SecondMoment s ξ μ) (hμ : 2 ≤ μ)
    (hc : 0 < c) (hs : Growth s c) : MovingDimension.Variance s ξ μ := by
  intro θ hθ ht ε he
  obtain ⟨D,hD,hD'⟩ := h.intervals hμ hc hs hθ ht he
  refine ⟨D,hD,?_⟩
  filter_upwards [hD'] with N hN u p hp hp1
  exact hN u p hp (hp1.trans (by norm_num)) _ (between_count _ _ _ _) (count_good _ _ _ _)

end BeyondBox.SelbergArc
