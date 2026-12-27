module

public import BeyondBox.HyperTransfer.Rational

/-!
# Power-scale Jordan content and the quadratic parity transfer
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.HyperTransfer

open scoped Topology

open BeyondBox.HyperTranslate Limit

variable {A B C α s σ b : ℝ} {f : ℝ → ℝ → ℝ} {D : ℝ → ℝ → Prop}

theorem step_limit (law : OriginLaw (fun _ _ => True) b (1-σ*b))
    (h : Admissible σ b) (hα : TypeTwo α) (hs : 0 < s) (hf : Step C f A) :
    Tendsto (fun n : ℕ => integral (near α σ s n) n C f * (n:ℝ)^σ / n)
      atTop (𝓝 (2*s*A)) := by
  induction hf with
  | zero => simp [integral]
  | corner a b ha hb hu hv =>
    refine (rectangle_limit law h hα hs ha hb).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [at_corner _ (by positivity) ha hb hu hv,rectangle]
    ring
  | add _ _ ih ig =>
    rw [mul_add]
    simpa only [Limit.add,add_mul,add_div] using ih.add ig
  | sub _ _ ih ig =>
    rw [mul_sub]
    simpa only [Limit.sub,sub_mul,sub_div] using ih.sub ig

theorem jordan_limit (law : OriginLaw (fun _ _ => True) b (1-σ*b))
    (h : Admissible σ b) (hα : TypeTwo α) (hs : 0 < s) (hD : Jordan D C A) :
    Tendsto (fun n : ℕ => ((pick (near α σ s n) n C D).card : ℝ) * (n:ℝ)^σ / (n:ℝ)^2)
      atTop (𝓝 (2*s*A)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨f,g,a,d,hf,hg,ha,hb,hu⟩ := hD.content (ε/2/(2*s)) (by positivity)
  have hl := step_limit law h hα hs hf
  have ht := step_limit law h hα hs hg
  filter_upwards [eventually_gt_atTop 0,Metric.tendsto_nhds.mp hl _ (half_pos he),
    Metric.tendsto_nhds.mp ht _ (half_pos he)] with n hn hv hw
  rw [Real.dist_eq,abs_lt] at hv hw ⊢
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h₁ := mono (near α σ s n) hp C fun x y hx hy => (hu x y hx hy).1
  have h₂ := mono (near α σ s n) hp C fun x y hx hy => (hu x y hx hy).2
  rw [grid] at h₁ h₂
  have hm {x y : ℝ} (hxy : x ≤ y) : x*(n:ℝ)^σ/n ≤ y*(n:ℝ)^σ/n :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxy (by positivity)) hp.le
  have ha' := (lt_div_iff₀ (by positivity : 0 < 2*s)).mp (by
    linarith only [ha] : A-a < ε/2/(2*s))
  have hb' := (lt_div_iff₀ (by positivity : 0 < 2*s)).mp (by
    linarith only [hb] : d-A < ε/2/(2*s))
  rw [show ((pick (near α σ s n) n C D).card : ℝ) * (n:ℝ)^σ / (n:ℝ)^2 =
    (pick (near α σ s n) n C D).card / (n:ℝ) * (n:ℝ)^σ / n by ring]
  constructor
  · linarith only [hm h₁,hv.1,ha']
  linarith only [hm h₂,hw.2,hb']

theorem sector_limit (law : OriginLaw (fun _ _ => True) b (1-σ*b))
    (h : Admissible σ b) (hα : TypeTwo α) (hs : 0 < s)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun n : ℕ =>
      ((sector (near α σ s n) n p q).card : ℝ) * (n:ℝ)^σ / (n:ℝ)^2)
      atTop (𝓝 (2*s*(1/((p:ℝ)*q)))) := by
  have hi := area.scale (by exact_mod_cast hp : (1:ℝ) ≤ p)
    (by exact_mod_cast hq : (1:ℝ) ≤ q)
  refine (jordan_limit law h (hα.mul (Nat.mul_pos hp hq)) hs hi).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : near (α*(p*q:ℕ)) σ s n = Limit.lift (near α σ s n) p q := by
    funext w
    simp only [near,Limit.lift,Nat.cast_mul,mul_assoc]
  rw [he,detach _ hp hq (by positivity)]

/-- Origin rectangles suffice, with no moment or
external analytic input left implicit. -/
theorem transfer_origin (law : OriginLaw (fun _ _ => True) b (1-σ*b))
    (h : Admissible σ b) (hα : TypeTwo α) (hs : 0 < s) :
    Tendsto (value α σ s) atTop (𝓝 s) := by
  have h₁ : 0 < (1:ℕ) := by decide
  have h₂ : 0 < (2:ℕ) := by decide
  have h₀₀ := sector_limit law h hα hs h₁ h₁
  have h₁₀ := sector_limit law h hα hs h₂ h₁
  have h₀₁ := sector_limit law h hα hs h₁ h₂
  have h₁₁ := sector_limit law h hα hs h₂ h₂
  have ht := ((h₀₀.sub h₁₀).sub h₀₁).add (h₁₁.const_mul 2)
  push_cast at ht
  have he : 2*s*(1/((1:ℝ)*1))-2*s*(1/((2:ℝ)*1))-
      2*s*(1/((1:ℝ)*2))+2*(2*s*(1/((2:ℝ)*2))) = s := by ring
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [value,bijection _ hn,parity]
  ring

end BeyondBox.HyperTransfer
