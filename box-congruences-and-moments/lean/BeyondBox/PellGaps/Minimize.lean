module

public import BeyondBox.PellGaps.Frame
public import BeyondBox.PellGaps.Shape
public import BeyondBox.PellGaps.Exclusion

/-!
# From balanced representations to actual least spacings
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

open Real
namespace Model
variable (G : Model)

theorem scaled_le {k M N : ℕ} {ρ : ℝ} (hk : Odd k) (hρ : 0 < ρ)
    (B : Block (G.q k) ρ M N) :
    scaled G.Q.α N ≤ (1+ρ)*G.T := by
  obtain ⟨p,hp⟩ := G.approx k hk
  obtain ⟨w,hw,he⟩ := B.witness
  have hg := gap_le_error G.Q.α hw p
  rw [he] at hg
  calc
    scaled G.Q.α N ≤ ((1+ρ)*G.q k) * |G.Q.α * G.q k - p| :=
      mul_le_mul B.cap hg (gap_bounds _ _).1 (by have := G.q_pos hk; positivity)
    _ = (1+ρ) * (|G.Q.α * G.q k - p| * G.q k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

theorem small_error {k : ℕ} {p : ℤ}
    (hp : |G.Q.α * G.q k - p| * G.q k ≤ G.T)
    (hlarge : 4 * G.Q.A * G.T ≤ (G.q k : ℝ)) :
    16 * G.Q.A * |G.Q.α * G.q k - p| ^ 2 ≤ G.Q.m := by
  have ha : (1 : ℝ) ≤ G.Q.A := by exact_mod_cast (show 1 ≤ G.Q.A from G.Q.pos)
  have hm : (1 : ℝ) ≤ G.Q.m := by exact_mod_cast G.Q.minimum_ge_one false
  have he : 4 * G.Q.A * |G.Q.α * G.q k - p| ≤ 1 := by
    apply le_of_mul_le_mul_right _ G.hT
    linarith [mul_le_mul_of_nonneg_left hlarge (abs_nonneg (G.Q.α * G.q k - p))]
  have hb : 0 ≤ 4 * G.Q.A * |G.Q.α * G.q k - p| :=
    mul_nonneg (by linarith) (abs_nonneg _)
  have hsq := pow_le_pow_left₀ hb he 2
  have hA : 0 ≤ (G.Q.A : ℝ)^2 - G.Q.A := by nlinarith
  linarith [mul_nonneg hA (sq_nonneg |G.Q.α * G.q k - p|)]

theorem many_minimizers {k M N : ℕ} {ρ : ℝ} (hk : Odd k) (hρ : ρ ≤ 1 / 4)
    (B : Block (G.q k) ρ M N) (hlarge : 4 * G.Q.A * G.T ≤ (G.q k : ℝ))
    (hexact : G.T = (G.Q.m : ℝ) / G.Q.S) :
    M ≤ multiplicity G.Q.α N := by
  obtain ⟨p,hp⟩ := G.approx k hk
  have hcap : (N : ℝ)^2 ≤ 5 / 4 * G.q k :=
    B.cap.trans (mul_le_mul_of_nonneg_right (by linarith) (Int.cast_pos.mpr (G.q_pos hk)).le)
  have hlow := G.Q.gap_lower_at_approx B.valid (G.q_pos hk) hcap (hp.trans_eq hexact)
    (G.small_error hp hlarge)
  refine B.count.trans (card_le_card fun w hw ↦ ?_)
  obtain ⟨hm,he⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨hm,le_antisymm ?_ (gap_le G.Q.α hm)⟩
  rw [he]
  exact (round_le _ p).trans hlow

theorem index_bounds {k M N : ℕ} {ρ : ℝ} (hk : Odd k) (hρ : ρ ≤ 1 / 4)
    (B : Block (G.q k) ρ M N) :
    G.P.E ^ k ≤ (N : ℝ)^2 ∧ (N : ℝ)^2 ≤ 8 * G.a * G.P.E ^ (2*k) := by
  refine ⟨(G.q_large hk).trans B.lower, B.cap.trans ?_⟩
  have hq := Int.cast_pos (R := ℝ) |>.mpr (G.q_pos hk)
  exact (mul_le_mul_of_nonneg_right (by linarith : 1+ρ ≤ 2) hq.le).trans
    (by linarith [G.q_small hk])

end Model
end BeyondBox.PellGaps
