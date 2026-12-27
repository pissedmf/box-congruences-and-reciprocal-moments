module

public import BeyondBox.PellGaps.Surd
public import BeyondBox.PellGaps.Limits

/-!
# A strict improvement from the residue restriction at square root of two over three
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

open Real Pell

def twoOrbit : Orbit := ⟨2,Solution₁.mk 3 2 (by decide),by decide,by decide⟩

theorem twoOrbit_fundamental : IsFundamental twoOrbit.u := by
  refine ⟨twoOrbit.hx,twoOrbit.hy,?_⟩
  intro b hb
  have h : b.x ^ 2 - 2 * b.y ^ 2 = 1 := b.prop
  change 3 ≤ b.x
  by_contra! hh
  rw [show b.x = 2 by omega] at h
  omega

theorem twoOrbit_mod (n : ℕ) :
    (3 ∣ twoOrbit.X n ↔ n % 2 = 1) ∧ twoOrbit.Y n % 4 = 2 * (n % 2 : ℕ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [Orbit.X_one,Orbit.Y_one]; decide
  | more n ih _ =>
    have hx : twoOrbit.X 2 = 17 := by
      rw [show 2 = 2*1 by decide, Orbit.X_double, Orbit.X_one]; decide
    have hy : twoOrbit.Y 2 = 12 := by
      rw [show 2 = 2*1 by decide, Orbit.Y_double, Orbit.X_one, Orbit.Y_one]; decide
    rw [Orbit.X_add, Orbit.Y_add, hx, hy, show twoOrbit.d = 2 by rfl]
    omega

theorem norm_one_mod_four {p q : ℤ} (h : 9 * p ^ 2 - 2 * q ^ 2 = 1) : q % 4 = 2 := by
  have hp : p ≠ 0 := by intro hp; rw [hp] at h; nlinarith
  have hm : (3 * |p|) ^ 2 - twoOrbit.d * |q| ^ 2 = 1 := by
    rw [show twoOrbit.d = 2 by rfl, mul_pow, sq_abs, sq_abs]
    linarith
  let v := Solution₁.mk (3 * |p|) |q| hm
  have hvx : 0 < v.x := mul_pos (by norm_num) (abs_pos.mpr hp)
  have hvy : 0 ≤ v.y := abs_nonneg _
  obtain ⟨n,hn⟩ := twoOrbit_fundamental.eq_pow_of_nonneg hvx hvy
  have hx : twoOrbit.X n = 3 * |p| := by rw [Orbit.X,← hn]; rfl
  have hy : twoOrbit.Y n = |q| := by rw [Orbit.Y,← hn]; rfl
  obtain ⟨h₁,h₂⟩ := twoOrbit_mod n
  rw [hx] at h₁
  rw [hy,h₁.mp (dvd_mul_right _ _)] at h₂
  rcases le_total 0 q with hq|hq
  · rw [abs_of_nonneg hq] at h₂; omega
  · rw [abs_of_nonpos hq] at h₂; omega

theorem norm_not_neg_one (p q : ℤ) : 9 * p ^ 2 - 2 * q ^ 2 ≠ -1 := by
  have hm : q^2 % 3 = 0 ∨ q^2 % 3 = 1 := by
    rw [sq, Int.mul_emod]
    have h : q%3 = 0 ∨ q%3 = 1 ∨ q%3 = 2 := by omega
    rcases h with h|h|h <;> rw [h] <;> decide
  omega

def thirdRootTwo : Quad := surd twoOrbit (by decide : (0 : ℤ) < 3)

theorem third_form (p q : ℤ) : thirdRootTwo.form p q = 9 * p^2 - 2 * q^2 := by
  simp only [thirdRootTwo,surd,Quad.form,show twoOrbit.d = 2 by rfl]
  ring

theorem third_m : thirdRootTwo.m = 1 := by
  have h := thirdRootTwo.minimum_le (r := false) (p := 1) (q := 2)
    (Or.inl one_ne_zero) (Or.inl rfl)
  rw [third_form] at h
  exact le_antisymm (h.trans (by decide)) (thirdRootTwo.minimum_ge_one _)

theorem third_restricted : thirdRootTwo.minimum true = 2 := by
  have h := thirdRootTwo.minimum_le (r := true) (p := 0) (q := 1)
    (Or.inr one_ne_zero) (Or.inr (by decide))
  rw [third_form] at h
  refine le_antisymm (h.trans (by decide)) ?_
  obtain ⟨p,q,hpq,ha,he⟩ := thirdRootTwo.minimum_attained true
  have hn := thirdRootTwo.form_ne hpq
  have ha' : q % 4 ≠ 2 := ha.resolve_left (by decide)
  rw [third_form] at hn he
  have hx := norm_not_neg_one p q
  have hy : 9 * p ^ 2 - 2 * q ^ 2 ≠ 1 := fun h₁ ↦ ha' (norm_one_mod_four h₁)
  have hb : 2 ≤ |9 * p ^ 2 - 2 * q ^ 2| := by
    rcases le_total 0 (9 * p ^ 2 - 2 * q ^ 2) with h₁|h₁
    · rw [abs_of_nonneg h₁]; omega
    · rw [abs_of_nonpos h₁]; omega
  exact hb.trans_eq he

theorem twoOrbit_s : twoOrbit.s = √2 := by
  rw [Orbit.s, show twoOrbit.d = 2 by rfl, Int.cast_ofNat]

theorem thirdRootTwo_bound : 2 / √72 ≤ spacingLiminf (√2 / 3) := by
  have hS : thirdRootTwo.S = √72 := by
    rw [thirdRootTwo, twoOrbit.surd_S, twoOrbit_s, Int.cast_ofNat]
    have he : (2 * 3 * √2)^2 = 72 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact (sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).mpr he.symm |>.symm
  have ha : thirdRootTwo.α = √2 / 3 := by simp [thirdRootTwo,surd,twoOrbit_s]
  simpa only [third_restricted,hS,ha,Int.cast_ofNat] using thirdRootTwo.lower_liminf true

end BeyondBox.PellGaps
