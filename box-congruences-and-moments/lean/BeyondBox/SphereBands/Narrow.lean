module

public import BeyondBox.SphereBands.Proper
public import BeyondBox.SphereBands.Rounding

/-!
# Forcing vanishing on entire normal grids and narrow intersections
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereBands

variable {d k M t : ℕ} {m : Measurement d M} {S T : Set (Normals k M)} {δ : ℝ}

def Slack (k M t : ℕ) (δ : ℝ) : Prop :=
  (k : ℝ) * t + 3 + 2 * ((M : ℝ)+1) * k <
    ((k : ℝ) * ((t : ℝ)-1)-1) * (1 + δ)

theorem choose_copies (hk : 1 ≤ k) (hδ : 0 < δ) (M : ℕ) :
    ∃ t : ℕ, 3 ≤ t ∧ Slack k M t δ := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨n, hn⟩ := exists_nat_gt (((k+1 : ℝ) * (1 + δ) + 3 +
    2 * ((M : ℝ)+1) * k) / ((k : ℝ) * δ))
  refine ⟨n+3, by omega, ?_⟩
  unfold Slack
  push_cast
  have h := (div_lt_iff₀ (mul_pos hk' hδ)).mp hn
  linarith [mul_pos hk' hδ]

/-- All bounded height errors are absorbed after the open has been fixed. -/
theorem height_conflict (hs : Slack k M t δ) (C B E : ℝ) (hB : 0 < B) (hE : 0 < E) :
    ∃ r : ℝ, ∀ R : ℝ, r ≤ R →
      ((k : ℝ) * t + 3) * Real.log R + ((M : ℝ)+1) * k * Real.log (B * R^2) + C <
      ((k : ℝ) * ((t : ℝ)-1)-1) * (-Real.log (E * R^(-δ) / R)) := by
  let gap := ((k : ℝ) * ((t : ℝ)-1)-1) * (1+δ) -
    ((k : ℝ) * t + 3 + 2 * ((M : ℝ)+1) * k)
  have hg : 0 < gap := sub_pos.mpr hs
  let err := ((M : ℝ)+1)*k * Real.log B + C +
    ((k : ℝ) * ((t : ℝ)-1)-1) * Real.log E
  refine ⟨Real.exp (err / gap + 1), fun R hR => ?_⟩
  have hr := (Real.exp_pos _).trans_le hR
  have hlog := Real.log_le_log (Real.exp_pos _) hR
  rw [Real.log_exp] at hlog
  have h := (div_lt_iff₀ hg).mp (show err / gap < Real.log R by linarith)
  rw [Real.log_mul hB.ne' (pow_ne_zero _ hr.ne'), Real.log_pow,
    Real.log_div (by positivity) hr.ne', Real.log_mul hE.ne' (by positivity), Real.log_rpow hr]
  unfold err gap at h
  push_cast
  linarith

/-- The vanishing statement for d-2 transverse measurements. -/
def NarrowSupport (m : Measurement d M) (S : Set (Normals k M)) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ (D : ℕ) (r : ℝ), 1 ≤ r ∧
    ∀ R : ℝ, r ≤ R → ∀ v ∈ S, ∀ (a : Fin k → ℝ) (A : Finset (Fin d → ℤ)),
      Narrow m R δ v a A → HasEquation A (level ((R : ℂ)^2)) D

/-- Uniform bounded-degree reduction. The tuple and the entire grid of
normal parameters are fixed inside the universal quantifier over sites. -/
theorem narrow_support (hk : 1 ≤ k) (hm : BoundedMeasurement m)
    (hT : Margin S T) (hc : HeightComparison m T) : NarrowSupport m S := by
  intro δ hδ hd
  obtain ⟨η, B, hη, hB, hmargin⟩ := hT
  obtain ⟨t, ht, hs⟩ := choose_copies hk hδ M
  obtain ⟨F, C, hopen⟩ := hc t ht
  let D := F.P.totalDegree
  have he : 0 < errorConstant M D η := by unfold errorConstant; positivity
  have hb : 0 < B+(D+1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) D]
  obtain ⟨r, hr⟩ := height_conflict hs C _ _ hb he
  refine ⟨D, max 1 (max r ((D+1 : ℝ) / η)), le_max_left .., ?_⟩
  intro R hR v hv a A hA
  obtain ⟨hR, ht'⟩ := max_le_iff.mp hR
  obtain ⟨hRr, hRη⟩ := max_le_iff.mp ht'
  have hR' : 0 < R := by linarith
  have hℂ : (R : ℂ) ≠ 0 := by exact_mod_cast hR'.ne'
  obtain ⟨hvb, hvt⟩ := hmargin v hv
  apply F.equation (pow_ne_zero 2 hℂ) (b := origin v R)
  intro X hX w hw
  by_contra hn
  have hΔ : 0 < errorConstant M D η * R^(-δ) / R := by positivity
  have had := grid_admissible hw hη hB hvb hvt hR hRη
  have hag := grid_agreement hm hw hR hd hη hA hX
  exact (hr R hRr).not_ge
    (hopen R _ _ _ X w hR hΔ (fun i => (hA _ (hX i)).1) had hag hn)

end BeyondBox.SphereBands
