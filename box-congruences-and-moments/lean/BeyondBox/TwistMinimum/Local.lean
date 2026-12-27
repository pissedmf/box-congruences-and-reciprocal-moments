module

public import BeyondBox.TwistMinimum.Weight
public import BeyondBox.TwistMinimum.Transform

/-!
# Saving the first minimum through the content sieve
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory BeyondBox.TwistFrames BeyondBox.TwistDirections BeyondBox.TwistAsymptotic BeyondBox.TwistPlanar
open scoped Classical

namespace BeyondBox.TwistMinimum

private theorem index_red {d g u : ℕ} (hc : d.Coprime g) (hm : d*g = u^2) (e : ℕ) :
    (red d e:ℝ) * (red g e:ℝ) * (Nat.gcd (u^2) e:ℝ) = (u:ℝ)^2 := by
  have h : red d e * red g e * Nat.gcd (u^2) e = u^2 := by
    rw [← hm, Nat.gcd_comm, gcd_product hc e, Nat.gcd_comm e d, Nat.gcd_comm e g,
      mul_mul_mul_comm, red, red, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
      Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  exact_mod_cast h

variable {u d g e a : ℕ} {U η L : ℝ}

private theorem red_lift {d e m : ℕ} {x : ℤ} (hd : d ∣ m) (hx : (red d e:ℤ) ∣ x) :
    (d:ℤ) ∣ (Nat.gcd m e:ℤ) * x := by
  have hc : Nat.gcd d e ∣ Nat.gcd m e :=
    Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) hd) (Nat.gcd_dvd_right _ _)
  have hg := mul_dvd_mul (Int.natCast_dvd_natCast.mpr hc) hx
  rwa [← Nat.cast_mul,red,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hg

theorem reduced_minimum (he : 0 < e) (hm : d*g = u^2)
    (hmin : ∀ v, lat d g a v → v ≠ 0 → L ≤ H v) :
    ∀ v, lat (red d e) (red g e) a v → v ≠ 0 → L / (Nat.gcd (u^2) e:ℝ) ≤ H v := by
  intro v hv hne
  let h := Nat.gcd (u^2) e
  have hp : 0 < h := Nat.gcd_pos_of_pos_right _ he
  have h₁ : d ∣ u^2 := hm ▸ dvd_mul_right _ _
  have h₂ : g ∣ u^2 := hm ▸ dvd_mul_left _ _
  have hx : lat d g a (times h v) := by
    refine ⟨red_lift h₁ hv.1,?_⟩
    simp only [times]
    rw [show (h:ℤ)*v.1 - (a:ℤ)*(h*v.2) = h * (v.1 - (a:ℤ)*v.2) by ring]
    exact red_lift h₂ hv.2
  have hn : times h v ≠ 0 := by
    intro hz
    have hpos : 0 < H (times h v) := by
      rw [H_times]
      exact mul_pos (by positivity) (H_pos hne)
    simp [hz,H] at hpos
  have hs := hmin _ hx hn
  rw [H_times,mul_comm] at hs
  exact (div_le_iff₀ (by exact_mod_cast hp)).mpr hs

private theorem empty_points (A B : ℤ) {d g : ℕ} (hd : 0 < d) (hg : 0 < g)
    (hmin : ∀ v, lat d g a v → v ≠ 0 → L ≤ H v) (hsmall : U/η < L) :
    points A B η U d g a = ∅ := by
  apply eq_empty_of_forall_notMem
  intro v hv
  obtain ⟨hl,hw⟩ := (points_mem hd hg).mp hv
  have hn : v ≠ 0 := by
    intro h
    have he : 0 < realQ A B (emb v) := (by positivity : 0 ≤ η^2*U^4).trans_lt hw.1.1
    simp [h,emb,realQ] at he
  exact hsmall.not_ge ((hmin v hl hn).trans (max_le hw.2.1 hw.2.2))

private theorem small_term (hη : 0 < η) (hη' : η < 1) (hU : 0 < U) (hL : 0 < L)
    (hLu : L ≤ (u:ℝ)) (he : 0 < e) {V : ℝ} (hV : 0 ≤ V)
    (hsmall : U/e/η < L / (Nat.gcd (u^2) e:ℝ)) :
    |U^2 * V / (u:ℝ)^2 * TwistPlanar.term u e| ≤ V * (U/L) * weight u e := by
  have hu := hL.trans_le hLu
  have hge : 1 ≤ (Nat.gcd (u^2) e:ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right _ he
  have hU' : U/e ≤ L := by
    refine le_trans ?_ (hsmall.le.trans (div_le_self hL.le hge))
    exact (le_div_iff₀ hη).mpr (mul_le_of_le_one_right (by positivity) hη'.le)
  have hrate : U/e * L / (u:ℝ)^2 ≤ 1 := by
    rw [div_le_one (by positivity), _root_.sq]
    exact mul_le_mul (hU'.trans hLu) hLu hL.le hu.le
  have h : U^2 * V / (u:ℝ)^2 * TwistPlanar.term u e =
      mob e * (V * (U/L) * weight u e * (U/e * L / (u:ℝ)^2)) := by
    rw [TwistPlanar.term, weight]
    field_simp
  have hw : 0 ≤ weight u e := by unfold weight; positivity
  rw [h, abs_mul, abs_of_nonneg (by positivity : 0 ≤ V * (U/L) * weight u e *
    (U/e * L / (u:ℝ)^2))]
  exact (mul_le_of_le_one_left (by positivity) (abs_mob_le _)).trans
    (mul_le_of_le_one_right (by positivity) hrate)

/-- Cost of one content. For a small dilation emptiness gives the necessary
saving even when the general discrepancy bound includes a constant term. -/
theorem local_error (A B : ℤ) (hη : 0 < η) (hη' : η < 1) (hU : 0 < U)
    (hL : 0 < L) (hLu : L ≤ (u:ℝ)) (hd : 0 < d) (hg : 0 < g) (he : 0 < e)
    (hc : d.Coprime g) (hm : d*g = u^2)
    (hmin : ∀ v, lat d g a v → v ≠ 0 → L ≤ H v) :
    |mob e * ((points A B η (U/e) (red d e) (red g e) a).card:ℝ) -
      U^2 * volume.real (realWindow (realQ A B) η) / (u:ℝ)^2 * TwistPlanar.term u e| ≤
      (216/η + volume.real (realWindow (realQ A B) η)) * (U/L) * weight u e := by
  have hd' := red_pos hd e
  have hg' := red_pos hg e
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  have hp : 0 < Nat.gcd (u^2) e := Nat.gcd_pos_of_pos_right _ he
  have hmin' := reduced_minimum he hm hmin
  let V := volume.real (realWindow (realQ A B) η)
  have hV : 0 ≤ V := measureReal_nonneg
  have hw : 0 ≤ weight u e := by unfold weight; positivity
  rcases lt_or_ge (U/e/η) (L / (Nat.gcd (u^2) e:ℝ)) with hsmall | hlarge
  · rw [empty_points A B hd' hg' hmin' hsmall, card_empty, Nat.cast_zero, mul_zero,
      zero_sub, abs_neg]
    refine (small_term hη hη' hU hL hLu he hV hsmall).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)) hw
  have ht : U^2 * V / (u:ℝ)^2 * TwistPlanar.term u e =
      mob e * ((U/(e:ℝ))^2 * V / ((red d e:ℝ) * (red g e:ℝ))) := by
    rw [TwistPlanar.term, ← index_red hc hm e]
    field_simp
  rw [ht, ← mul_sub, abs_mul]
  have hL' : 0 < L / (Nat.gcd (u^2) e:ℝ) := by positivity
  refine ((mul_le_of_le_one_left (abs_nonneg _) (abs_mob_le e)).trans
    (raw A B hη (div_pos hU he') hL' hd' hg' a hmin')).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hV) (by positivity)) hw)
  rw [show 216/η * (U/L) * weight u e =
      216 * (U/e/η / (L / (Nat.gcd (u^2) e:ℝ))) by rw [weight]; field_simp]
  have h₁ := (one_le_div hL').mpr hlarge
  rw [mul_div_assoc 4]
  linarith

end BeyondBox.TwistMinimum
