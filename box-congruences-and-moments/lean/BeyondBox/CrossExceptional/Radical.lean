module

public import BeyondBox.TwistLong.Box
public import BeyondBox.TwistFrames.Roots
public import BeyondBox.TwistKummer.Heights

/-!
# Uniform radical estimate with positive real thresholds
-/

@[expose] public section

noncomputable section

open Finset Filter Real BeyondBox.GranvilleTwists OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.CrossExceptional


abbrev Models := TwistLong.Presentation

/-- A single coefficient works for all cutoffs up to C H, including
square-part thresholds below one. -/
def Box (A B : ℤ) (t C K : ℝ) : Prop :=
  ∀ H Y : ℝ, 0 < H → H ≤ C*t^1000 → 0 < Y → ∀ S : Finset (ℤ × ℤ),
    (∀ x ∈ S, IsCoprime x.1 x.2 ∧ TwistKummer.binary A B x.1 x.2 ≠ 0 ∧
      |(x.1:ℝ)| ≤ H ∧ |(x.2:ℝ)| ≤ H ∧
        Y ≤ (squarePart (TwistKummer.binary A B x.1 x.2) : ℝ)) →
    (S.card : ℝ) ≤ K * (1 + H^2/Y)

variable {A B : ℤ} {C ε : ℝ}

theorem weight_le (x : ℤ × ℤ) (hp : IsCoprime x.1 x.2)
    (hq : TwistKummer.binary A B x.1 x.2 ≠ 0) :
    (squarePart (TwistKummer.binary A B x.1 x.2) : ℝ) ≤ TwistLong.weight A B x := by
  have hv : TwistFrames.VPrim x := Int.isCoprime_iff_nat_coprime.mp hp
  have hz : TwistFrames.Q A B x ≠ 0 := hq
  obtain ⟨hm, d, hsf, he⟩ := TwistLong.part_split hz
  have hs := (sq_dvd_iff hz (squarePart (TwistFrames.Q A B x))).mpr (dvd_refl _)
  have hh := TwistFrames.int_sq_dvd.mp hs
  rw [he, TwistDirections.square_divisibility hsf hm (part_pos hz)] at hh
  rw [TwistLong.weight, ite_eq_left ⟨hv,hz⟩]
  exact Nat.cast_le.mpr (Nat.le_of_dvd hm hh)

theorem box_eventually (hd : 4*A^3 + 27*B^2 ≠ 0) (M : Models A B)
    (v : TruncatedHeightInequality) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, Box A B t C (t ^ ε) := by
  let δ := ε/2000
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨D, hD, hb⟩ := TwistLong.box hd M v δ hδ
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (show 0 < ε/2 by positivity)).eventually
      (eventually_ge_atTop (D * C ^ δ))] with t ht hK
  intro H Y hH hU hY S hS
  rcases S.eq_empty_or_nonempty with h | ⟨x,hx⟩
  · rw [h, card_empty, Nat.cast_zero]
    positivity
  have Hx (y : ℤ × ℤ) (hy : y ∈ S) : TwistFrames.H y ≤ H :=
    max_le (hS y hy).2.2.1 (hS y hy).2.2.2.1
  have h1 : 1 ≤ H := by
    have hn : x ≠ 0 := by
      intro h
      exact (hS x hx).2.1 (by rw [h]; simp [TwistKummer.binary])
    exact (TwistLong.height_one hn).trans (Hx x hx)
  have hK' : D * H ^ δ ≤ t ^ ε := by
    calc
      _ ≤ D * ((C*t^1000) ^ δ) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow hH.le hU hδ.le) hD.le
      _ = D * C^δ * t^(ε/2) := by
        rw [mul_rpow hC.le (by positivity), ← rpow_natCast_mul ht.le,
          show (↑(1000:ℕ) : ℝ)*δ = ε/2 by unfold δ; norm_num; ring, mul_assoc]
      _ ≤ t^(ε/2) * t^(ε/2) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = t^ε := by rw [← rpow_add ht, add_halves]
  refine (hb H (max 1 Y) h1 (le_max_left _ _) S ?_).trans ?_
  · intro y hy
    obtain ⟨hp,hq,_,_,hs⟩ := hS y hy
    exact ⟨Hx y hy, max_le (TwistLong.one_le_weight
      (Int.isCoprime_iff_nat_coprime.mp hp) hq) (hs.trans (weight_le y hp hq))⟩
  · exact mul_le_mul hK' (add_le_add le_rfl
      (div_le_div_of_nonneg_left (sq_nonneg H) hY (le_max_right _ _))) (by positivity)
      (by positivity)

end BeyondBox.CrossExceptional
