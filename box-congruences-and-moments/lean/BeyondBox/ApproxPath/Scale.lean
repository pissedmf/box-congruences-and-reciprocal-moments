module

public import BeyondBox.ApproxPath.Positive

/-!
# Uniform rational windows from strict exponent inequalities
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.MultiplierMoment
open scoped Classical

namespace BeyondBox.ApproxPath

structure Fit (p : Profile) (σ d : ℝ) : Prop where
  hs : 0 < σ
  phase : 1+σ/2 < d
  sides : d*p.a < 1
  short : d*p.b < d-σ

structure Slack (p : Profile) (σ d ω : ℝ) : Prop extends Fit p σ d where
  pos : 0 < ω
  small : 2*ω ≤ 1
  approx : ω ≤ 2*d-2-σ
  residue : σ+4*ω ≤ d
  sides' : (d+ω)*p.a ≤ 1-2*ω
  short' : (d+ω)*p.b < d-σ
  cost : 2*ω ≤ d*p.g

variable {p : Profile} {σ d ω s : ℝ}

theorem Fit.margin (h : Fit p σ d) : ∃ ω : ℝ, Slack p σ d ω := by
  have hd : 1 < d := by linarith [h.phase,h.hs]
  have hd' := zero_lt_one.trans hd
  have ha := p.hb.trans_le p.ha
  have h₁ : p.a ≤ 1 := by nlinarith [h.sides,mul_pos (sub_pos.mpr hd) ha]
  have h₂ := p.ha.trans h₁
  have h₃ : σ < d := by linarith [h.short,mul_pos hd' p.hb]
  have hp : 0 < min (1/2) (min (2*d-2-σ) (min ((d-σ)/4)
      (min ((1-d*p.a)/3) (min (d-σ-d*p.b) (d*p.g/2))))) := by
    simp only [lt_min_iff]
    have hg := mul_pos hd' p.hg
    exact ⟨by norm_num,by linarith [h.phase],by linarith,by linarith [h.sides],
      by linarith [h.short],by linarith⟩
  obtain ⟨ω,hw,hu⟩ := exists_between hp
  simp only [lt_min_iff] at hu
  refine ⟨ω,h,hw,?_,?_,?_,?_,?_,?_⟩ <;>
    nlinarith [mul_le_mul_of_nonneg_left h₁ hw.le,mul_le_mul_of_nonneg_left h₂ hw.le]

namespace Slack

theorem side_band (h : Slack p σ d ω) (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, (N:ℝ)^d ≤ q → (q:ℝ) ≤ (N:ℝ)^(d+ω) →
      Window p N q s σ (2*ω) := by
  have hd : 1 < d := by linarith [h.phase,h.hs]
  filter_upwards [eventually_gt_atTop (0:ℕ),
    grow (A:=2) hd zero_lt_one,grow (A:=2) h.short' (half_pos hs),
    decay (A:=2*s) (neg_neg_of_pos h.hs) zero_lt_one] with N hn hN hbig ht
  intro q hl hu
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hn'
  have hq' := (Real.rpow_pos_of_pos hp d).trans_le hl
  have hq : 0 < q := Nat.cast_pos.mp hq'
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have ha := p.hb.trans_le p.ha
  have hs₁ := (power_band hp hl hu ha.le).2
  have hs₂ := (power_band_neg hp hl hu (neg_nonpos.mpr p.hg.le)).2
  have hq₃ : q ≤ q^3 := Nat.le_self_pow (by decide) _
  have h₂ : 2*N ≤ q := by
    rw [Real.rpow_one,one_mul] at hN
    exact_mod_cast hN.le.trans hl
  refine ⟨hn,hq,hs,by linarith [h.pos],?_,h₂.trans hq₃,?_,?_,?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_le hn' (by linarith [h.residue] : σ+2*(2*ω) ≤ d)).trans hl
  · exact hs₁.trans (Real.rpow_le_rpow_of_exponent_le hn' h.sides')
  · exact hs₂.trans (Real.rpow_le_rpow_of_exponent_le hn' (by linarith [h.cost]))
  intro t h₁ h₂
  have tp := (half_pos hs).trans_le h₁
  have htest : (q:ℝ)^p.b + 1 ≤ t*q*(N:ℝ)^(-σ) := by
    calc
      _ ≤ 2*((q:ℝ)^p.b) := by linarith [Real.one_le_rpow hq1 p.hb.le]
      _ ≤ 2*(N:ℝ)^((d+ω)*p.b) :=
        mul_le_mul_of_nonneg_left (power_band hp hl hu p.hb.le).2 (by norm_num)
      _ ≤ s/2*(N:ℝ)^(d-σ) := hbig.le
      _ = s/2*(N:ℝ)^d*(N:ℝ)^(-σ) := by
        rw [sub_eq_add_neg,Real.rpow_add hp,mul_assoc]
      _ ≤ _ := by gcongr
  have hcut : (q:ℝ)^p.b ≤ (⌊t*q*(N:ℝ)^(-σ)⌋₊:ℝ) := by
    linarith only [htest,Nat.lt_floor_add_one (t*q*(N:ℝ)^(-σ))]
  have hr : t*q*(N:ℝ)^(-σ) ≤ q := by
    rw [mul_right_comm]
    exact mul_le_of_le_one_left hq'.le
      ((mul_le_mul_of_nonneg_right h₂ (by positivity)).trans ht.le)
  exact band_mem.mpr ⟨Nat.cast_pos.mp ((Real.rpow_pos_of_pos hq' p.b).trans_le hcut),
    (Nat.cast_le.mp ((Nat.floor_le (by positivity)).trans hr)).trans hq₃,hcut⟩

end Slack

theorem full_fit {σ : ℝ} (hs : 0 < σ) (hu : σ < 2) :
    ∃ k : ℕ, Fit (fullProfile k) σ (1+σ/2+(2-σ)/8) := by
  let d := 1+σ/2+(2-σ)/8
  have hd : d < 2 := by unfold d; linarith
  have hl : σ < d := by unfold d; linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (max (d/(1-d/2)) (d/(d-σ)))
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hk
  rw [div_lt_iff₀ (by linarith)] at ha
  rw [div_lt_iff₀ (by linarith)] at hb
  have hc : (0:ℝ) < k+4 := by positivity
  refine ⟨k,hs,by linarith,?_,?_⟩
  · change d*(1/2+1/((k:ℝ)+4)) < 1
    rw [mul_add,mul_one_div,mul_one_div,← lt_sub_iff_add_lt',div_lt_iff₀ hc]
    linarith
  · change d*(1/((k:ℝ)+4)) < d-σ
    rw [mul_one_div,div_lt_iff₀ hc]
    linarith

theorem four_fit {σ : ℝ} (hs : 0 < σ) (hu : σ ≤ 5/4) :
    Fit fourProfile σ (1+σ/2+0.001) := by
  constructor <;> norm_num [fourProfile] <;> linarith

end BeyondBox.ApproxPath
