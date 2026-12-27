module

public import BeyondBox.SparseSieve.Buffer
public import BeyondBox.SparseSieve.Grid
public import BeyondBox.Endpoint.Index

/-!
# Choosing the buffered consecutive convergents
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real Filter BeyondBox.Pairs.Endpoint BeyondBox.Pairs.Endpoint.CF

/-- The uniform lower bound in C04, with the nearest-integer inequality
written for every candidate numerator. -/
def ExponentTwo (α : ℝ) : Prop :=
  Irrational α ∧ ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ q : ℕ, 0 < q → ∀ a : ℤ, c ≤ |α*q - a| * (q:ℝ)^(1+ε)

def First (α L : ℝ) (n : ℕ) : Prop :=
  mag L 31 * reserve L ≤ (α.convergent n).den ∧
    ∀ m < n, ((α.convergent m).den:ℝ) < mag L 31 * reserve L

variable {α L : ℝ} {r b : ℚ}

theorem first_exists (hi : Irrational α) (L : ℝ) : ∃ n, First α L n := by
  have h : ∃ n : ℕ, mag L 31 * reserve L ≤ (α.convergent n).den :=
    ((large.comp (tends hi)).eventually (eventually_ge_atTop _)).exists
  exact ⟨Nat.find h,Nat.find_spec h,fun _ hm => lt_of_not_ge (Nat.find_min h hm)⟩

theorem link_error (h : Link α r b) :
    |α*r.den - r.num| * b.den ≤ 1 := by
  have hd : 0 < (r.den:ℝ) := Nat.cast_pos.mpr r.den_pos
  have he : α*r.den - r.num = (α-(r:ℝ))*r.den := by
    rw [Rat.cast_def,sub_mul,div_mul_cancel₀ _ hd.ne']
  rw [he,abs_mul,abs_of_pos hd]
  apply le_of_mul_le_mul_left _ (show 0 < (r.den:ℝ)^2 by positivity)
  have hu := h.compare.1
  unfold severity at hu
  linarith

theorem link_det (h : Link α r b) :
    det r.den b.den r.num b.num ^ 2 = 1 := by
  have hh : |(det r.den b.den r.num b.num:ℝ)| = 1 := by
    unfold det
    push_cast
    exact h.det
  have hsq : (det r.den b.den r.num b.num:ℝ)^2 = 1 := by
    rw [← sq_abs,hh,one_pow]
  exact_mod_cast hsq

theorem next_small (hα : ExponentTwo α) {a δ : ℝ} (ha : a ≤ 32) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ r b : ℚ, Link α r b → (r.den:ℝ) ≤ mag L a →
      (b.den:ℝ) ≤ mag L (a + δ) := by
  obtain ⟨c,hc,h⟩ := hα.2 (δ/100) (by positivity)
  filter_upwards [mag_absorb (1/c) (show a + δ/2 < a + δ by linarith),
    eventually_gt_atTop (0:ℝ)] with L hc' hL
  intro r b e hr
  have hp : 0 < (r.den:ℝ) := Nat.cast_pos.mpr r.den_pos
  have hb : 0 < (b.den:ℝ) := Nat.cast_pos.mpr b.den_pos
  have hl := log_le_log hp hr
  rw [log_mag] at hl
  have hm : (r.den:ℝ) ^ (1+δ/100) ≤ mag L (a+δ/2) := by
    rw [rpow_def_of_pos hp,mag,exp_le_exp]
    have hd := mul_le_mul_of_nonneg_right ha (show 0 ≤ δ*L by positivity)
    linarith [mul_le_mul_of_nonneg_right hl hδ.le,mul_pos hδ hL]
  refine le_trans ?_ hc'
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ hc]
  have hk := mul_le_mul_of_nonneg_right (h _ r.den_pos r.num) hb.le
  have hu := mul_le_mul_of_nonneg_right (link_error e)
    (rpow_pos_of_pos hp (1+δ/100)).le
  linarith

/-- Both denominators are `P^(31+o(1))`. The estimate holds for any
index with the exact first-crossing property. -/
theorem first_band (hα : ExponentTwo α) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, First α L n →
      ((α.convergent (n+1)).den:ℝ) ≤ mag L (31 + δ) := by
  filter_upwards [reserve_subpower (by positivity : 0 < δ/3),
    next_small hα (a:=31+δ/3) (δ:=δ/3) (by linarith) (by positivity),
    next_small hα (a:=31+δ/3+δ/3) (δ:=δ/3) (by linarith) (by positivity),
    eventually_gt_atTop (0:ℝ)] with L hr h₀ h₁ hL
  intro n hn
  rw [show 31 + δ = 31+δ/3+δ/3+δ/3 by ring]
  refine h₁ _ _ (adjacent hα.1 n) ?_
  cases n with
  | zero =>
    rw [convergent_zero,Rat.den_intCast,Nat.cast_one]
    exact (mag_one hL (by positivity)).le
  | succ n =>
    apply h₀ _ _ (adjacent hα.1 n)
    rw [← mag_mul]
    exact (hn.2 n (Nat.lt_succ_self _)).le.trans
      (mul_le_mul_of_nonneg_left hr (mag_pos _ _).le)

end BeyondBox.SparseSieve
