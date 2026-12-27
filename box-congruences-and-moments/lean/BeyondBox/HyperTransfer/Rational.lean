module

public import BeyondBox.HyperTransfer.Zero

/-!
# The rational product law at a power-scale target
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.HyperTransfer

open scoped Topology

open BeyondBox.HyperTranslate Hyperbola

variable {A B s σ b α : ℝ} {q : ℕ → ℕ} {a : ℕ → ℤ}

theorem relative_limit {f g : ℕ → ℝ}
    (hg : ∀ᶠ n in atTop, 0 < g n)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |f n - g n| ≤ ε * g n) :
    Tendsto (fun n => f n / g n) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hg,h _ (half_pos he)] with n hp hs
  rw [Real.dist_eq,div_sub_one hp.ne',abs_div,abs_of_pos hp]
  exact ((div_le_iff₀ hp).mpr hs).trans_lt (half_lt_self he)

theorem one_side_limit
    (law : OriginLaw (fun _ _ => True) b (1-σ*b)) (h : Admissible σ b)
    (hq : Tendsto q atTop atTop) (hb : logScale q id b)
    (ha : ∀ᶠ n in atTop, IsCoprime (a n) (q n : ℤ))
    (hs : 0 < s) (hA : 0 < A) (hB : 0 < B) :
    Tendsto (fun n => oneSide (a n) (q n) (length σ s q n) (A*n) (B*n) *
      (n : ℝ)^σ / (n:ℝ)^2) atTop (𝓝 (s*(A*B))) := by
  let K := length σ s q
  let U (n : ℕ) := ⌊A*n⌋₊
  let H (n : ℕ) := ⌊B*n⌋₊
  let g (n : ℕ) := (K n:ℝ)*U n*H n/q n
  let f (n : ℕ) := oneSide (a n) (q n) (K n) (A*n) (B*n)
  have hu : logScale q U b := side_scale hq hb hA
  have hv : logScale q H b := side_scale hq hb hB
  have hk : logScale q K (1-σ*b) := length_scale hq hb h hs
  have hi : Tendsto (fun n => (U n : ℝ)/H n) atTop (𝓝 (A/B)) := by
    refine ((side_ratio hA).div (side_ratio hB) hB.ne').congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact div_div_div_cancel_right₀ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0) _ _
  have hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |f n-g n| ≤ ε*g n := by
    simpa only [f,g,oneSide_floor] using law q U H K a hq hv hk ha trivial (A/B) (by positivity) hi
  have hg : ∀ᶠ n in atTop, 0 < g n := by
    filter_upwards [hq.eventually (eventually_gt_atTop 0),
      (large_of_scale hq hu h.bp).eventually (eventually_gt_atTop 0),
      (large_of_scale hq hv h.bp).eventually (eventually_gt_atTop 0),
      (large_of_scale hq hk h.cp).eventually (eventually_gt_atTop 0)] with n hn h₁ h₂ h₃
    unfold g
    positivity
  have hm : Tendsto (fun n => g n * (n:ℝ)^σ / (n:ℝ)^2) atTop (𝓝 (s*(A*B))) := by
    have ht' := tendsto_nat_floor_div_atTop.comp (radius_large hq hb h hs)
    have hm := (ht'.mul_const s).mul ((side_ratio hA).mul (side_ratio hB))
    rw [one_mul] at hm
    refine hm.congr' ?_
    filter_upwards [hq.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with n hn hp
    change ((K n:ℝ) / (s * q n / (n:ℝ)^σ) * s) *
      ((U n : ℝ)/n * ((H n : ℝ)/n)) = (K n:ℝ)*U n*H n/q n * (n:ℝ)^σ / (n:ℝ)^2
    field_simp
  have ht' := (relative_limit hg hl).mul hm
  rw [one_mul] at ht'
  refine ht'.congr' ?_
  filter_upwards [hg] with n hn
  change f n/g n * (g n * (n:ℝ)^σ / (n:ℝ)^2) = f n * (n:ℝ)^σ / (n:ℝ)^2
  field_simp

/-- The limit on rational products includes the central residue. -/
theorem rational_limit {r : ℕ → ℚ}
    (law : OriginLaw (fun _ _ => True) b (1-σ*b)) (h : Admissible σ b)
    (hr : Approximates α σ b r) (hs : 0 < s)
    (hA : 0 < A) (hB : 0 < B) :
    Tendsto (fun n => rectangle (r n) σ s A B n * (n:ℝ)^σ / (n:ℝ)^2)
      atTop (𝓝 (2*s*(A*B))) := by
  have hc : ∀ᶠ n in atTop, IsCoprime (r n).num ((r n).den : ℤ) :=
    Eventually.of_forall fun n => (r n).isCoprime_num_den
  have hn := hc.mono fun _ hv => hv.neg_left
  have hb := scale_flip hr.scale h.bp
  have hz := zero_small h hr.large hb hc hA hB
  have hu := one_side_limit law h hr.large hb hc hs hA hB
  have hv := one_side_limit law h hr.large hb hn hs hA hB
  rw [show 2*s*(A*B) = 0+s*(A*B)+s*(A*B) by ring]
  refine ((hz.add hu).add hv).congr' ?_
  filter_upwards [((tendsto_rpow_atTop h.pos).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop (2*s))] with n hh
  change 2*s < (n:ℝ)^σ at hh
  rw [rational_identity _ _ _ _ _ n hs (by linarith) hh,add_mul,add_mul,
    add_div,add_div]
  rfl

end BeyondBox.HyperTransfer

/-! ## Changing the coefficient at a shrinking scale -/

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.HyperTransfer

open scoped Topology

open BeyondBox.HyperTranslate Limit

variable {A B α β s σ b η : ℝ} {n : ℕ}

theorem rectangle_le (hn : 0 < n) (ha : 0 < A) (hb : 0 < B)
    (h : |α-β| * ((n:ℝ)^2 * (n:ℝ)^σ) ≤ η/(A*B)) :
    rectangle α σ s A B n ≤ rectangle β σ (s+η) A B n := by
  apply Nat.cast_le.mpr
  apply card_le_card
  rintro ⟨i,j⟩ hi
  obtain ⟨hi,hj,z,hz⟩ := mem_rect.mp hi
  refine mem_rect.mpr ⟨hi,hj,z,?_⟩
  have hi' := (Nat.cast_le.mpr hi.2).trans (Nat.floor_le (by positivity : 0 ≤ A*n))
  have hj' := (Nat.cast_le.mpr hj.2).trans (Nat.floor_le (by positivity : 0 ≤ B*n))
  have hp : |α-β| * ((i*j:ℕ):ℝ) ≤ η/(n:ℝ)^σ := by
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul hi' hj' (Nat.cast_nonneg _) (by positivity)) (abs_nonneg _)).trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith only [(le_div_iff₀ (by positivity : 0 < A*B)).mp h]
  rw [show β*((i*j:ℕ):ℝ)-z = (α*((i*j:ℕ):ℝ)-z)-(α-β)*((i*j:ℕ):ℝ) by ring,
    add_div]
  refine (abs_sub _ _).trans (add_le_add hz ?_)
  rwa [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (i*j))]

theorem rectangle_limit
    (law : OriginLaw (fun _ _ => True) b (1-σ*b)) (h : Admissible σ b)
    (hα : TypeTwo α) (hs : 0 < s) (hA : 0 < A) (hB : 0 < B) :
    Tendsto (fun n : ℕ => rectangle α σ s A B n * (n:ℝ)^σ / (n:ℝ)^2)
      atTop (𝓝 (2*s*(A*B))) := by
  obtain ⟨r,hr⟩ := approximants hα h
  rw [Metric.tendsto_nhds]
  intro ε he
  let η := min (s/2) (ε/(4*(A*B)))
  have hp : 0 < η := by unfold η; positivity
  have hu : η ≤ s/2 := min_le_left _ _
  have hv : η*(4*(A*B)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hl := rational_limit law h hr (show 0 < s-η by linarith) hA hB
  have ht := rational_limit law h hr (show 0 < s+η by positivity) hA hB
  filter_upwards [eventually_gt_atTop 0,hr.phase.eventually
      (gt_mem_nhds (by positivity : 0 < η/(A*B))),
    Metric.tendsto_nhds.mp hl _ (half_pos he),
    Metric.tendsto_nhds.mp ht _ (half_pos he)] with n hn hε hl' ht'
  rw [Real.dist_eq,abs_lt] at hl' ht' ⊢
  have h₁ := rectangle_le (s:=s) hn hA hB hε.le
  rw [abs_sub_comm] at hε
  have h₂ := rectangle_le (s:=s-η) hn hA hB hε.le
  rw [sub_add_cancel] at h₂
  have hm {x y : ℝ} (hxy : x ≤ y) : x*(n:ℝ)^σ/(n:ℝ)^2 ≤ y*(n:ℝ)^σ/(n:ℝ)^2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxy (by positivity)) (by positivity)
  constructor
  · linarith only [hm h₂,hl'.1,hv]
  linarith only [hm h₁,ht'.2,hv]

end BeyondBox.HyperTransfer
