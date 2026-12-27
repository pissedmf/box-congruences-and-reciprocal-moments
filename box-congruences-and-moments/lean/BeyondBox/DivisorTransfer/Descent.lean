module

public import BeyondBox.DivisorTransfer.Cost

/-!
# Binary horizontal descent with decreasing heights
-/

@[expose] public section

noncomputable section

open Finset Real BeyondBox.HyperCompletion BeyondBox.Pairs.Size
open scoped Classical

namespace BeyondBox.DivisorTransfer

variable {q : ℕ} [NeZero q] {a x y : ZMod q}
variable {r i j d e n k u v m X Y N : ℕ} {B D L K H Z ρ : ℝ}

variable {f : ZMod q → ℝ} {g : ℕ → ℕ} {b l : ℕ}

def area (q X l u : ℕ) := (X:ℝ)*(↑(u-l:ℕ):ℝ)/q

theorem area_nn (q X l u : ℕ) : 0 ≤ area q X l u := by unfold area; positivity

omit [NeZero q] in
theorem areas (hl : l ≤ v) (hu : v ≤ u) :
    2*(area q (2^m) v u + area q (2^m) l v) = area q (2^(m+1)) l u := by
  unfold area
  rw [Nat.cast_sub hl,Nat.cast_sub hu,Nat.cast_sub (hl.trans hu)]
  push_cast
  ring

omit [NeZero q] in
theorem descend (hv : Variation f D) (hw : Uniform f D Z) (hd : 0 ≤ D) (hz : 0 ≤ Z)
    (hg : Antitone g) (hl : l ≤ g (b+2^m)) (hu : g b ≤ u) (k : ℕ) :
    |stairs f g b (2^m) l| ≤ D * cost k Z (area q (2^m) l u) := by
  induction k generalizing m b l u with
  | zero =>
    refine (stairs_abs hv hg hu l (2^m)).trans (mul_le_mul_of_nonneg_left ?_ hd)
    change 1 + area q (2^m) l u ≤ _
    simp only [cost,Nat.cast_zero,zero_add,one_mul,pow_zero,div_one]
    exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl
  | succ k ih =>
    cases m with
    | zero =>
      rw [pow_zero,stairs_one]
      refine (hw _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hd)
      refine le_trans ?_ (cost_one _ hz (area_nn _ _ _ _))
      unfold area
      gcongr
    | succ m =>
      have hsplit : 2^(m+1) = (2:ℕ)^m+2^m := by rw [pow_succ,mul_two]
      have hl' : l ≤ g (b+2^m) := hl.trans (hg (by
        rw [hsplit]; exact Nat.add_le_add_left (Nat.le_add_right _ _) _))
      have hu' : g (b+2^m) ≤ u := (hg (Nat.le_add_right _ _)).trans hu
      have left := ih (m:=m) (b:=b) (l:=g (b+2^m)) le_rfl hu
      have right := ih (m:=m) (b:=b+2^m) (l:=l) (u:=g (b+2^m))
        (by rw [add_assoc,← hsplit]; exact hl) le_rfl
      have whole := hw b (l+1) (2^m) (g (b+2^m)-l)
      have step := cost_step k hz (area_nn q (2^m) _ _) (area_nn q (2^m) _ _)
        (areas hl' hu')
      conv_lhs => rw [hsplit,stairs_add,stairs_split hg hl' le_rfl]
      refine (abs_add_le _ _).trans (le_trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add whole left)) right) ?_)
      rw [← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left step hd

end BeyondBox.DivisorTransfer
