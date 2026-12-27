module

public import BeyondBox.TwistLogTest.Data

/-!
# Interpolation from integer boxes to all real cutoffs
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLogTest

lemma bracket {F : ℕ → ℕ} (hf : Monotone F) (hb : ∀ k, k ≤ F k)
    {Y : ℕ} (hy : 0 < Y) {X : ℝ} (hx : (F Y : ℝ) ≤ X) :
    ∃ y ≥ Y, (F y : ℝ) ≤ X ∧ X < F (y+1) := by
  have he : ∃ k : ℕ, X < F (k+1) := by
    obtain ⟨k,hk⟩ := exists_nat_gt X
    exact ⟨k,hk.trans_le (Nat.cast_le.mpr ((Nat.le_succ _).trans (hb _)))⟩
  let y := Nat.find he
  have hlt : X < F (y+1) := Nat.find_spec he
  have hy' : Y ≤ y := by
    by_contra! h
    exact hlt.not_ge ((Nat.cast_le.mpr (hf (show y+1 ≤ Y from h))).trans hx)
  refine ⟨y,hy',?_,hlt⟩
  have hmin := Nat.find_min he (show y-1 < y by omega)
  rw [Nat.sub_add_cancel (hy.trans_le hy')] at hmin
  exact le_of_not_gt hmin

lemma cutoff_bracket {W n Y : ℕ} (hW : 0 < W) (hn : 40 ≤ n) (hy : 0 < Y)
    {X : ℝ} (hx : (cutoff W n Y : ℝ) ≤ X) :
    ∃ y ≥ Y, (cutoff W n y : ℝ) ≤ X ∧ X < cutoff W n (y+1) := by
  refine bracket ?_ ?_ hy hx
  · intro i j hij
    unfold cutoff
    gcongr
  · intro k
    by_cases h : k = 0
    · simp [h]
    have h1 : k ≤ k^(4*n) := by
      exact (pow_one k).symm.le.trans
        (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by omega))
    have h2 : k ≤ 32*W*k^(4*n) :=
      h1.trans (Nat.le_mul_of_pos_left _ (by positivity))
    exact h2.trans ((pow_one _).symm.le.trans
      (Nat.pow_le_pow_right ((Nat.pos_of_ne_zero h).trans_le h2) (by decide : 1 ≤ 4)))

def interpolationCost (W n : ℕ) : ℝ :=
  (32*W*(2:ℝ)^(4*n))^2 * (4*(4*(n:ℝ)+1)*(2*W))^4

lemma interpolationCost_pos {W : ℕ} (hW : 0 < W) (n : ℕ) :
    0 < interpolationCost W n := by unfold interpolationCost; positivity

lemma interpolate {W y n : ℕ} {X : ℝ} (hW : 0 < W) (hy : 1 ≤ y)
    (hl : 32*W ≤ y) (hx : 1 ≤ X) (hu : X < cutoff W n (y+1)) :
    Real.sqrt X * Real.log X ^ 4 ≤ interpolationCost W n *
      ((y:ℝ)^(4*n*2) * (Real.log (y+1 : ℕ)/(2*W))^4) := by
  have hi : 0 < X := by linarith
  have hsq : Real.sqrt X ≤ (32*W*(2:ℝ)^(4*n))^2 * (y:ℝ)^(4*n*2) := by
    have hxx := Real.sqrt_le_sqrt hu.le
    unfold cutoff at hxx
    rw [Nat.cast_pow,show (4 : ℕ) = 2*2 from rfl,pow_mul,
      Real.sqrt_sq (sq_nonneg _)] at hxx
    refine hxx.trans ?_
    calc
      _ ≤ (↑(32*W*(2*y)^(4*n)) : ℝ)^2 := by gcongr; omega
      _ = _ := by
        simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,pow_mul]
        ring
  have hlg : Real.log X ≤ (4*(4*(n:ℝ)+1)*(2*W)) * (Real.log (y+1 : ℕ)/(2*W)) := by
    have hupper : cutoff W n (y+1) ≤ ((y+1)^(4*n+1))^4 := by
      rw [pow_succ (y+1) (4*n),mul_comm ((y+1)^(4*n))]
      unfold cutoff
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) 4
    have hu' := Real.log_le_log hi (hu.le.trans (Nat.cast_le.mpr hupper))
    simp only [Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,
      Nat.cast_one] at hu'
    refine hu'.trans_eq ?_
    push_cast
    field_simp
  refine (mul_le_mul hsq (pow_le_pow_left₀ (Real.log_nonneg hx) hlg 4)
    (by positivity) (by positivity)).trans_eq ?_
  unfold interpolationCost
  ring

theorem transfer {W y n : ℕ} {X N : ℝ} (hW : 0 < W) (hy : 1 ≤ y)
    (hl : 32*W ≤ y) (hx : 1 ≤ X) (hu : X < cutoff W n (y+1))
    (hlog : 6*(W:ℝ) ≤ Real.log y)
    (hcnt : (y:ℝ)^(4*n*2)/16 * (Real.log (y+1 : ℕ)/(2*W))^4 ≤ N + (y:ℝ)^(4*n*2)) :
    (1/(32*interpolationCost W n)) * (Real.sqrt X * Real.log X ^ 4) ≤ N := by
  have he := interpolate hW hy hl hx hu
  let R := (y:ℝ)^(4*n*2)
  let L := Real.log (y+1 : ℕ) / (2*W)
  have hh : 3 ≤ L := by
    unfold L
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*W)]
    have hy' : (0:ℝ) < y := by exact_mod_cast hy
    linarith [Real.log_le_log hy' (Nat.cast_le.mpr (Nat.le_succ y))]
  have hR : 0 ≤ R := by unfold R; positivity
  have hc : R * L^4 ≤ 32 * N := by
    change R/16 * L^4 ≤ N + R at hcnt
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hh 4) hR]
  have hA := interpolationCost_pos hW n
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact he.trans ((mul_le_mul_of_nonneg_left hc hA.le).trans_eq (by ring))

end BeyondBox.TwistLogTest
