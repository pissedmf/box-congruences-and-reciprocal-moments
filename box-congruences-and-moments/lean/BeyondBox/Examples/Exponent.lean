module

public import BeyondBox.Examples.Repel

/-!
# Certifying the irrationality exponent is exactly three
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Limit
open scoped Topology

namespace Endpoint

variable {α C H K s t ε X : ℝ} {m n p q M N u v d k : ℕ} {r : ℚ}

open Hyperbola

namespace Examples

variable {f : ℕ → ℚ} {β : ℝ}

def Jumps (f : ℕ → ℚ) := ∀ ε : ℝ, 0 < ε →
  ∃ᶠ n in atTop, Q f n^2 ≤ Q f n ^ ε * Q f (n+1)

theorem Repels.upper (h : Repels α) : Limit.exponent α ≤ (3:ℝ) := by
  apply sSup_le
  rintro z ⟨t,rfl,ht⟩
  rw [EReal.coe_le_coe_iff]
  by_contra! he
  obtain ⟨m,⟨b,_,hh⟩,hm,hr⟩ := (ht.and_eventually
    ((eventually_gt_atTop (0:ℕ)).and (h 1 one_pos))).exists
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hu := hh.trans_le (rpow_le_rpow_of_exponent_le h₁
    (neg_le_neg (show ((3:ℕ):ℝ) ≤ t by norm_num; exact he.le)))
  rw [rpow_neg hp.le,rpow_natCast,sub_div' hp.ne',mul_comm α,abs_div,abs_of_pos hp] at hu
  have hi := hr b
  field_simp at hu
  linarith

theorem tracks.bound (ha : tracks α f) (n : ℕ) :
    severity α (f n)*Q f (n+1) ≤ 2*Q f n^2 := by
  have h₁ := qpos f n
  have h₂ := qpos f (n+1)
  have he := (le_div_iff₀ (by positivity)).mp (ha n)
  change Q f n^3 * |α-(f n:ℝ)| * Q f (n+1) ≤ _
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (Q f n))]

theorem Chain.power (h : Chain f) (ha : tracks α f) (hi : Irrational α)
    (hj : Jumps f) {t : ℝ} (ht : t < 3) : LiouvilleWith t α := by
  refine ⟨3,(den.comp h.large).frequently ?_⟩
  refine (hj (3-t) (by linarith)).mono ?_
  intro n hn
  change ∃ b : ℤ, α ≠ b/(f n).den ∧ |α-b/(f n).den| < 3/(Q f n)^t
  refine ⟨(f n).num,by rw [← Rat.cast_def]; exact hi.ne_rat _,?_⟩
  rw [← Rat.cast_def]
  have hp := qpos f n
  have hq := qpos f (n+1)
  have hr := ha.bound n
  have he : severity α (f n) ≤ 2*Q f n ^ ((3:ℝ)-t) := by
    apply le_of_mul_le_mul_right _ hq
    linarith only [hn,hr]
  rw [show (3:ℝ)-t=((3:ℕ):ℝ)-t by norm_num,rpow_sub hp,rpow_natCast] at he
  change Q f n^3*|α-(f n:ℝ)| ≤ _ at he
  apply lt_of_mul_lt_mul_left _ (pow_pos hp 3).le
  exact he.trans_lt (by rw [← mul_div_assoc,← mul_div_assoc,mul_comm _ (3:ℝ)]; gcongr; norm_num)

theorem Chain.three (h : Chain f) (ha : tracks α f) (hu : Slow f) (hj : Jumps f) :
    Limit.exponent α = (3:ℝ) := by
  have hr := h.repels ha hu
  refine le_antisymm hr.upper ?_
  by_contra! he
  obtain ⟨t,ht,ht'⟩ := EReal.exists_between_coe_real he
  exact ht.not_ge (le_exponent (h.power ha hr.irrational hj (EReal.coe_lt_coe_iff.mp ht')))

end Examples

end Endpoint

end BeyondBox.Pairs
