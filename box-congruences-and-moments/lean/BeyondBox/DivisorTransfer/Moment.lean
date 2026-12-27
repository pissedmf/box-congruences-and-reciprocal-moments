module

public import BeyondBox.DivisorTransfer.Center

/-!
# A lower bound from the independent translation moment
-/

@[expose] public section

noncomputable section

open Finset Real BeyondBox.HyperCompletion BeyondBox.Pairs.Size
open scoped Classical

namespace BeyondBox.DivisorTransfer

variable {q : ℕ} [NeZero q] {a x y : ZMod q}
variable {r i j d e n k u v m X Y N : ℕ} {B D L K H Z ρ : ℝ}

/-- The open input displayed in the combined text.  The two sums are over
independent uniform translates, with the factor q² cleared. -/
def CenteredMoment (a : ZMod q) (r : ℕ) (L : ℝ) : Prop :=
  ∀ X Y : ℕ, X ≤ q → Y ≤ q → 1 ≤ (X:ℝ)*Y/q →
    ∑ x : ZMod q, ∑ y : ZMod q,
      |count a x y X Y - units x X * units y Y / q.totient|^(2*r)
      ≤ (q:ℝ)^2 * L * ((X:ℝ)*Y/q)^r

theorem incoming (F : ZMod q → ℝ) (x : ZMod q) (hf : ∀ z, 0 ≤ F z)
    (hd : d < q) (hl : ∀ i ≤ d, K ≤ F (x+i)) :
    ((d:ℝ)+1)*K ≤ ∑ z : ZMod q, F z := by
  rw [← Fintype.sum_equiv (Equiv.addLeft x) (fun z => F (x+z)) F (fun _ => rfl),
    sum_residues]
  calc
    _ = ∑ _ ∈ range (d+1), K := by simp
    _ ≤ ∑ i ∈ range (d+1), F (x+i) :=
      sum_le_sum fun i hi => hl i (Nat.le_of_lt_succ (mem_range.mp hi))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hd) (fun _ _ _ => hf _)

theorem nearby (h : CenteredMoment a r L) (hX : X ≤ q) (hY : Y ≤ q)
    (hl : 1 ≤ (X:ℝ)*Y/q) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hK : 0 ≤ K)
    (hk : ∀ i j : ℕ, (i:ℝ) ≤ ρ*X → (j:ℝ) ≤ ρ*Y →
      K ≤ |rect (weight a) (x+i) (y+j) X Y|) :
    ρ^2 * ((X:ℝ)*Y) * K^(2*r) ≤ (q:ℝ)^2 * L * ((X:ℝ)*Y/q)^r := by
  let F (z w : ZMod q) := |rect (weight a) z w X Y|^(2*r)
  have hF (z w) : 0 ≤ F z w := by unfold F; positivity
  have small (n : ℕ) (hn : n ≤ q) : ⌊ρ*n⌋₊ < q :=
    (Nat.floor_lt (by positivity)).mpr
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hρ)
        (mul_lt_of_lt_one_left (Nat.cast_pos.mpr (NeZero.pos q)) hρ'))
  have H : (∑ z : ZMod q, ∑ w : ZMod q, F z w) ≤ (q:ℝ)^2 * L * ((X:ℝ)*Y/q)^r := by
    simpa only [F,centered] using h X Y hX hY hl
  refine le_trans ?_ H
  rw [show ρ^2 * ((X:ℝ)*Y) * K^(2*r) = ρ*X*(ρ*Y*K^(2*r)) by ring]
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (ρ*X)).le
    (by positivity)) ?_
  refine incoming _ x (fun z => sum_nonneg fun _ _ => hF z _) (small X hX) ?_
  intro i hi
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (ρ*Y)).le
    (by positivity)) ?_
  refine incoming _ y (hF _) (small Y hY) ?_
  intro j hj
  exact pow_le_pow_left₀ hK (hk i j ((Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity)))
    ((Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity)))) _

end BeyondBox.DivisorTransfer
