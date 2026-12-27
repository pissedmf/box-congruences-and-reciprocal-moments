module

public import BeyondBox.CommonFrequency.Mean

/-!
# Lifting inverse multipliers and accounting for the gcd strata
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q Q g H K : ℕ} {D : ℝ} [NeZero q]

def Reduced (q : ℕ) (A : Finset ℕ) : Prop := ∀ a ∈ A, a < q ∧ a.Coprime q

theorem inverse_cast (hd : Q ∣ q) {a : ℕ} (ha : a.Coprime q) :
    (((a : ZMod q)⁻¹).val : ZMod Q) = (a : ZMod Q)⁻¹ := by
  have h := congrArg (ZMod.castHom hd (ZMod Q)) (ZMod.coe_mul_inv_eq_one _ ha)
  rw [map_mul,map_natCast,map_one,ZMod.castHom_apply,ZMod.cast_eq_val] at h
  exact left_inv_eq_right_inv (by rw [mul_comm]; exact h)
    (ZMod.coe_mul_inv_eq_one _ (ha.coprime_dvd_right hd))

theorem inverse_lift [NeZero Q] (hd : Q ∣ q) {A : Finset ℕ} (ha : Reduced q A)
    (f : ZMod Q → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ a ∈ A, f (a : ZMod Q)⁻¹ ≤ ((q/Q : ℕ) : ℝ) * ∑ b : ZMod Q, f b := by
  let e (a : ℕ) := (a : ZMod q)⁻¹
  have he : Set.InjOn e A := by
    intro a h b h' hab
    have h1 := ZMod.coe_mul_inv_eq_one _ (ha a h).2
    have h2 := ZMod.coe_mul_inv_eq_one _ (ha b h').2
    unfold e at hab
    rw [hab] at h1
    have he : (a : ZMod q) = (b : ZMod q) :=
      left_inv_eq_right_inv h1 (by rw [mul_comm]; exact h2)
    have hv := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (ha a h).1,ZMod.val_natCast_of_lt (ha b h').1] at hv
  have h := sum_le_sum_of_subset_of_nonneg (f := fun x : ZMod q => f x.val)
    (subset_univ (A.image e)) (fun _ _ _ => hf _)
  rw [sum_image he,full_period hd f,nsmul_eq_mul] at h
  refine le_trans (le_of_eq ?_) h
  exact sum_congr rfl fun a h => congrArg f (inverse_cast hd (ha a h).2).symm

omit [NeZero q] in
theorem offset_small {g : ℕ} (hg : 0 < g) (z H : ℕ) : offset g z H ≤ H := by
  have him := Nat.mod_lt z hg
  have hz := Nat.mod_add_div z g
  have ht := Nat.div_mul_le_self (z+H) g
  rw [← offset_add,add_mul,mul_comm _ g,mul_comm (offset _ _ _) g] at ht
  by_contra! h
  have hh := Nat.mul_le_mul_left g (show H+1 ≤ offset g z H from h)
  rw [mul_add,mul_one] at hh
  have := Nat.le_mul_of_pos_left H hg
  omega

omit [NeZero q] in
theorem shifted_product (hg : 0 < g) (hK : K ≤ H) (z : ℕ) :
    g * (offset g z H * (K/g)) ≤ 2 * H * K := by
  rcases le_or_gt g K with h|h
  · rw [← mul_assoc]
    exact Nat.mul_le_mul ((offset_bounds hg z H).1.trans (by omega)) (Nat.div_le_self _ _)
  · simp [Nat.div_eq_of_lt h]

theorem stratum_average (hd : Loss q D) (hK : K ≤ H) (hH : H ≤ q) (hk : H*K ≤ q)
    {A : Finset ℕ} (ha : Reduced q A) (hg : g ∈ q.divisors)
    [NeZero (q/g)] (z : ℕ) :
    ∑ a ∈ A, roof q (q/g) (z/g) (offset g z H) (K/g) H (a : ZMod (q/g))⁻¹ ≤
      40 * D^7 * H^2 * K := by
  have hg' := Nat.pos_of_mem_divisors hg
  have hq := Nat.dvd_of_mem_divisors hg
  have hQ : q/g ∣ q := Nat.div_dvd_of_dvd hq
  have he : q/(q/g) = g := Nat.div_div_self hq (NeZero.ne q)
  have hp := shifted_product hg' hK z
  have hp' : offset g z H * (K/g) ≤ 2*(q/g) := by
    apply Nat.le_of_mul_le_mul_left _ hg'
    rw [mul_left_comm g 2,Nat.mul_div_cancel' hq]
    exact hp.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hk)
  have hu : K/g ≤ offset g z H := (Nat.div_le_div_right hK).trans (offset_bounds hg' z H).2
  have hm := (Nat.div_le_self K g).trans (hK.trans hH)
  have hn := hd.nn
  refine (inverse_lift hQ ha _ (roof_nn _ _ _ _ _)).trans ?_
  rw [he]
  refine (mul_le_mul_of_nonneg_left
    (roof_total hd (Nat.div_le_self _ _) hm hu hp' H (z/g)) (Nat.cast_nonneg _)).trans ?_
  have hp'' : (g : ℝ) * (offset g z H * ((K/g : ℕ) : ℝ)) ≤ 2*H*K := by exact_mod_cast hp
  convert mul_le_mul_of_nonneg_left hp'' (show (0 : ℝ) ≤ 20*D^7*H by positivity) using 1 <;> ring

end BeyondBox.CommonFrequency
