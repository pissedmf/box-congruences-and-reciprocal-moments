module

public import BeyondBox.UniformLittlewood.Paths
public import BeyondBox.UniformLittlewood.Forbidden
public import BeyondBox.UniformLittlewood.Supported
public import Mathlib.Order.LiminfLimsup

/-!
# C10. A fixed threshold on sparse bands for the prime two
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.UniformLittlewood

namespace Singleton

open Filter

/-- A constant threshold is possible because the single-prime system has only
one family of centres in each binary slice. -/
def threshold : ℝ := 1 / 65536

def targets (k : ℕ) : Set ℝ :=
  {c | ∃ j : ℕ, band j k ∧ c ∈ centers 2 1 j k}

def danger (k : ℕ) : Set ℝ :=
  {x | ∃ c ∈ targets k, |2^k * x - c| ≤ threshold}

theorem scarce (n : ℕ) : Scarce danger n 16 := by
  intro t _
  refine ⟨{1},fun _ => targets (n+t),threshold,
    by norm_num [threshold],by norm_num [threshold],by norm_num,by norm_num [threshold],?_,?_⟩
  · rintro _ _ c ⟨i,hi,hc⟩ d ⟨j,hj,hd⟩ hne
    have he := band_unique hi hj
    subst j
    exact centers_separated (by decide : 0 < 2) 1 i _ _ hc _ hd hne
  · intro x hx
    exact ⟨1,mem_singleton_self _,hx⟩

/-- The schedule uses sixteen binary digits at each refinement. -/
def plan : Schedule where
  P := danger
  L := fun _ => 16
  start := 0
  s := 1/2
  pos := by norm_num
  small := by norm_num
  mono := monotone_const
  large := fun _ _ => by decide
  ample := by
    intro n _
    rw [← Real.rpow_natCast_mul (by norm_num),
      show ((16:ℕ):ℝ)*(1/2) = ((8:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    norm_num
  sparse := fun n _ => scarce n

variable {x : ℝ}

theorem stage (hx : ∀ k, x ∉ danger k) (j : ℕ) :
    threshold ≤ U {2} (stageHeight j) x 0 := by
  have hQ : 0 < stageHeight j := by unfold stageHeight; positivity
  apply U_lower (by exact_mod_cast hQ)
  intro u hu huQ
  by_contra! h
  obtain ⟨m,i,a,hm,he,ha⟩ := center_of_bad (S := {2}) (p := 2) (by simp) hu
    (by exact_mod_cast hQ) h
  rw [show ({2} : Set ℕ) \ {2} = ∅ by simp,smoothPart_empty] at he
  have huQ' : u ≤ stageHeight j := by exact_mod_cast huQ
  have hmQ := (Nat.le_of_dvd hu (show m ∣ u by rw [he]; exact dvd_mul_left _ _)).trans huQ'
  let k := Nat.log 2 (stageHeight j * m)
  have hk0 : 3^j ≤ k := Nat.le_log_of_pow_le (by decide) (Nat.le_mul_of_pos_right _ hm)
  have hk1 : k ≤ 2*3^j := by
    have hh := Nat.log_mono_right (b := 2) (Nat.mul_le_mul_left (stageHeight j) hmQ)
    rw [stageHeight, ← pow_add,Nat.log_pow (by decide), ← two_mul] at hh
    exact hh
  have hlo : 2^k ≤ stageHeight j * m := Nat.pow_log_le_self _ (by positivity)
  have hhi : stageHeight j * m < 2*2^k := by
    rw [mul_comm (2:ℕ),← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  apply hx k
  refine ⟨2^k*((a:ℝ)/u),⟨j,⟨hk0,hk1⟩,m,i,a,one_pos,hm,?_,hhi,?_⟩,?_⟩
  · rwa [← he]
  · rw [← he]
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^k)]
  have hlo' : (2:ℝ)^k ≤ (stageHeight j:ℝ)*m := by exact_mod_cast hlo
  have hh := (lt_div_iff₀ ((by positivity : (0:ℝ) < 2^k).trans_le hlo')).mp ha
  exact (mul_le_mul_of_nonneg_right hlo' (abs_nonneg _)).trans
    ((mul_comm _ _).trans_le hh.le)

theorem power_supported (i : ℕ) : Supported {2} (2^i) :=
  supported_pow (supported_prime Nat.prime_two (by simp)) _

theorem bounded (x : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (fun Q : ℝ => U {2} Q x 0) := by
  refine ⟨1,(eventually_ge_atTop (1:ℝ)).mono ?_⟩
  intro Q hQ
  change U {2} Q x 0 ≤ 1
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near hQ (by norm_num : (1:ℝ) < 2)
  have hm : 0 < (2:ℕ)^i := by positivity
  refine (U_le hm (by exact_mod_cast hi)).trans ?_
  rw [weight_eq_inv hm (power_supported i),← div_eq_mul_inv,Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_succ,mul_comm] at hi'
  have hr := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^i)).mpr hi'
  refine (mul_le_mul hr.le (AddCircle.norm_le_half_period 1 one_ne_zero)
    (norm_nonneg _) (by norm_num)).trans ?_
  norm_num

theorem limsup_pos (hx : ∀ k, x ∉ danger k) :
    0 < limsup (fun Q : ℝ => U {2} Q x 0) atTop := by
  refine (show 0 < threshold by norm_num [threshold]).trans_le
    (le_limsup_of_frequently_le ?_ (bounded x))
  apply frequently_atTop.mpr
  intro Q
  obtain ⟨j,hj⟩ := exists_nat_gt Q
  have hh : j < stageHeight j := (Nat.lt_pow_self (by decide : 1 < 3)).trans
    (Nat.lt_pow_self (by decide : 1 < 2))
  exact ⟨_,hj.le.trans (Nat.cast_le.mpr hh.le),stage hx j⟩

theorem free_window (j n : ℕ) (hl : 2*3^j < n) (hu : n+16 ≤ 3^(j+1)) :
    window danger n 16 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨t,ht,c,⟨i,⟨hi,hi'⟩,_⟩,_⟩
  have ht' := mem_range.mp ht
  rcases le_or_gt i j with h|h
  · have := Nat.pow_le_pow_right (by decide : 0 < 3) h
    omega
  · have := Nat.pow_le_pow_right (by decide : 0 < 3) (show j+1 ≤ i from h)
    omega

end Singleton

end BeyondBox.UniformLittlewood
