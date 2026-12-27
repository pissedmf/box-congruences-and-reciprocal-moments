module

public import BeyondBox.Hooley.Rational
public import BeyondBox.MovingObstruction.Threshold

/-!
# Approximation and uniformity in the arc center
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.Hooley

open Size

/-! ## Rational approximation at scales below the transition -/

section

open BeyondBox.MovingObstruction

variable {α κ t s X p c C : ℝ} {r : ℚ}

theorem exponent_choice (hi : Irrational α) (ht : 0 < t) (hc : t < criticalScale α) :
    ∃ κ s : ℝ, 1 < κ ∧ ¬ LiouvilleWith κ α ∧ 0 < s ∧
      0 < 2-s ∧ (κ-1)*(t+2*s) = 2-s := by
  have ht' : Limit.exponent α < ((1+2/t : ℝ) : EReal) :=
    lt_of_not_ge fun h => hc.not_ge ((criticalScale_le_iff hi ht).mpr h)
  obtain ⟨κ,hκ,hκ'⟩ := EReal.exists_between_coe_real ht'
  have hk := EReal.coe_lt_coe_iff.mp ((two_le_exponent hi).trans_lt hκ)
  have hκ₁ : 1 < κ := by linarith
  have h : (κ-1)*t < 2 := (lt_div_iff₀ ht).mp (by linarith [EReal.coe_lt_coe_iff.mp hκ'])
  let s := (2-(κ-1)*t)/(1+2*(κ-1))
  have hp : 0 < 1+2*(κ-1) := by linarith
  have hs : 0 < s := div_pos (sub_pos.mpr h) hp
  have he : (κ-1)*(t+2*s) = 2-s := by
    have hw : s*(1+2*(κ-1)) = 2-(κ-1)*t := div_mul_cancel₀ _ hp.ne'
    linarith
  refine ⟨κ,s,hκ₁,fun h => hκ.not_ge (Limit.le_exponent h),hs,?_,he⟩
  rw [← he]
  exact mul_pos (sub_pos.mpr hκ₁) (by positivity)

theorem approximation (hi : Irrational α) (hκ : 1 < κ) (hl : ¬ LiouvilleWith κ α)
    (hr : 0 < 2-s) (he : (κ-1)*(t+2*s) = 2-s) :
    ∀ᶠ X : ℝ in atTop, ∃ r : ℚ,
      X^(t+2*s) ≤ r.den ∧ (r.den:ℝ) ≤ X^(2-s) ∧
      |α-(r:ℝ)| * r.den ≤ 1/X^(2-s) := by
  filter_upwards [(tendsto_rpow_atTop hr).eventually (Limit.lower hi hl),
    eventually_ge_atTop (1:ℝ)] with X hx hn
  have hp := zero_lt_one.trans_le hn
  obtain ⟨r,hq,ha⟩ := Arc.approximate α (one_le_rpow hn hr.le)
  have hq' : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  refine ⟨r,?_,hq,?_⟩
  · have h : X^(2-s) ≤ exp ((κ-1)*log r.den) := hx r ha
    rw [rpow_def_of_pos hp,← he,exp_le_exp] at h
    rw [rpow_def_of_pos hp,← Real.le_log_iff_exp_le hq']
    exact (mul_le_mul_iff_right₀ (sub_pos.mpr hκ)).mp (by linarith only [h])
  rw [show α*r.den-r.num = (α-(r:ℝ))*r.den by rw [Rat.cast_def]; field_simp,
    abs_mul,abs_of_pos hq'] at ha
  exact ha

theorem phase_budget (hx : 0 < X) (hc : 0 < c)
    (h₁ : 1 ≤ c*X^s) (h₂ : 2*C^2 ≤ c*X^s)
    (hq : X^(t+2*s) ≤ r.den) (ha : |α-(r:ℝ)| * r.den ≤ 1/X^(2-s))
    (hp : c*X^(-t) ≤ p) :
    X^s ≤ r.den*p ∧ |α-(r:ℝ)| * (C^2 * X^2) ≤ p/2 := by
  have hs := rpow_pos_of_pos hx s
  have hq' : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have h : c * X^s * X^s ≤ r.den*p := by
    refine le_trans ?_ (mul_le_mul hq hp (by positivity) hq'.le)
    rw [show X^(t+2*s) * (c*X^(-t)) = c*(X^(t+2*s)*X^(-t)) by ring,
      ← rpow_add hx,show t+2*s + -t = s+s by ring,rpow_add hx]
    exact le_of_eq (mul_assoc _ _ _)
  refine ⟨(by simpa using mul_le_mul_of_nonneg_right h₁ hs.le : X^s ≤ c*X^s*X^s).trans h,?_⟩
  have he : 2 * C^2 * X^s ≤ r.den*p := (mul_le_mul_of_nonneg_right h₂ hs.le).trans h
  have hu := mul_le_mul_of_nonneg_right ha (show 0 ≤ 2*C^2*X^2 by positivity)
  have hv : 1/X^(2-s)*(2*C^2*X^2) = 2*C^2*X^s := by
    rw [rpow_sub hx,rpow_two]
    field_simp
  rw [hv] at hu
  apply (mul_le_mul_iff_right₀ hq').mp
  linarith only [hu,he]

end

/-! ## B08 upper bound for a fixed irrational coefficient -/

section

open BeyondBox.MovingObstruction

variable {α t c C u p : ℝ} {n m : ℕ} {P : ℕ → Prop} {r : ℚ}

theorem shadow (hp : 0 < p) (ha : |α-(r:ℝ)| * (m:ℝ)^2 ≤ p/2)
    (hP : ∀ w, P w → Limit.closed α u p w) :
    chosen P m ⊆ chosen (Arc.inside r (u-p) (3*p)) m := by
  intro v hv
  obtain ⟨hv,h⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨hv,?_⟩
  obtain ⟨z,hl,hu⟩ := hP _ h
  have hx := (mem_Icc.mp (product_range m v hv)).2
  have he : |α*((v.1*v.2:ℕ):ℝ)-(r:ℝ)*((v.1*v.2:ℕ):ℝ)| ≤ p/2 := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (v.1*v.2) (α:=ℝ))]
    have hv' : ((v.1*v.2:ℕ):ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hx
    exact (mul_le_mul_of_nonneg_left hv' (abs_nonneg _)).trans ha
  rw [abs_le] at he
  exact ⟨z,by linarith,by linarith⟩

theorem chosen_le (P : ℕ → Prop) (m : ℕ) : ((chosen P m).card:ℝ) ≤ (m:ℝ)^2 := by
  have h := card_filter_le (box m) (fun v => P (v.1*v.2))
  rw [box,card_product,segment_card,← sq] at h
  exact_mod_cast h

/-- The center and the treatment of both endpoints may vary with n and p. -/
theorem irrational_square (mean : Mean) (sieve : CKPS) (hi : Irrational α) (ht : 0 < t)
    (h : t < criticalScale α) (hc : 0 < c) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ u p : ℝ, c*(n:ℝ)^(-t) ≤ p →
      ∀ P : ℕ → Prop, (∀ w, P w → Limit.closed α u p w) →
      ((chosen P ⌊C*n⌋₊).card:ℝ) ≤ K * (n:ℝ)^2 * p * loss n := by
  obtain ⟨κ,s,hκ,hl,hs,hr,he⟩ := exponent_choice hi ht h
  obtain ⟨K,hK,hR⟩ := rational_arc mean sieve hs hs hC
  refine ⟨3 * max K (C^2),mul_pos (by norm_num) (hK.trans_le (le_max_left _ _)),?_⟩
  have ht' := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hu := ((tendsto_rpow_atTop hs).comp ht').const_mul_atTop hc
  filter_upwards [hR,ht'.eventually large_loss,ht'.eventually (approximation hi hκ hl hr he),
    hu.eventually (eventually_ge_atTop (1:ℝ)),hu.eventually (eventually_ge_atTop (2*C^2)),
    ht'.eventually (eventually_gt_atTop (0:ℝ))] with n hn hL hq h₁ h₂ hn' u p hp P hP
  have hn' : 0 < (n:ℝ) := hn'
  have hL : 1 ≤ loss n := hL.1
  have hL' := zero_lt_one.trans_le hL
  have hp' := (mul_pos hc (rpow_pos_of_pos hn' (-t))).trans_le hp
  have hb := side_sq hC n
  rw [Nat.cast_pow] at hb
  rcases le_total (3*p) 1 with h₃|h₃
  · obtain ⟨r,hl',hr',ha⟩ := hq
    obtain ⟨hk,hd⟩ := phase_budget (r:=r) (s:=s) (C:=C) hn' hc h₁ h₂ hl' ha hp
    have hq' := Nat.cast_pos (α:=ℝ) |>.mpr r.den_pos
    have hx := shadow hp' ((mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans hd) hP
    have he' : (n:ℝ)^s ≤ r.den*(3*p) :=
      hk.trans (mul_le_mul_of_nonneg_left (by linarith) hq'.le)
    refine (Nat.cast_le.mpr (card_le_card hx)).trans
      ((hn r hr' _ _ (by positivity) h₃ he').trans ?_)
    rw [show K*(n:ℝ)^2*(3*p) = 3*K*(n:ℝ)^2*p by ring]
    gcongr
    exact le_max_left _ _
  refine (chosen_le P _).trans (hb.trans ?_)
  calc
    _ ≤ C^2 * (n:ℝ)^2 * (3*p) * loss n := by
      exact (le_mul_of_one_le_right (by positivity) h₃).trans
        (le_mul_of_one_le_right (by positivity) hL)
    _ = 3*C^2*(n:ℝ)^2*p*loss n := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end

end BeyondBox.Hooley
