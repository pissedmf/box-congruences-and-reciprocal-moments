module

public import BeyondBox.CommonFrequency.SignedSum
public import BeyondBox.CommonFrequency.Lifts

/-!
# A nonnegative envelope for every choice of signed frequency block
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q Q g U M H K : ℕ} {D : ℝ} [NeZero Q]

def signedRoof (q Q z U M H : ℕ) [NeZero Q] (b : ZMod Q) : ℝ :=
  (∑ k ∈ Ico 1 Q, (H : ℝ) * weight Q k * signedMax q Q z U M k b) / (Q : ℝ)^2

theorem signedRoof_nn (q z U M H : ℕ) (b : ZMod Q) : 0 ≤ signedRoof q Q z U M H b :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (weight_nonneg _ _)) (signedMax_nn _ _ _ _ _ _))
    (sq_nonneg _)

theorem signedRoof_total (hd : Loss q D) (hQ : Q ≤ q) (hM : M ≤ q) (hu : M ≤ U)
    (hprod : U*M ≤ 2*Q) (H z : ℕ) :
    ∑ b : ZMod Q, signedRoof q Q z U M H b ≤ 40 * D^10 * H * U * M := by
  have hq : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hn := hd.nn
  have hg : ∑ k ∈ Ico 1 Q, (Q.gcd k : ℝ) * weight Q k ≤ D * (Q * D) :=
    (gcd_total (NeZero.pos Q)).trans (mul_le_mul (hd.small hQ)
      (mul_le_mul_of_nonneg_left (hd.harmonic hQ) (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (hp _)) hn)
  unfold signedRoof
  rw [← sum_div,div_le_iff₀ (by positivity : (0 : ℝ) < Q^2),sum_comm]
  let A := 40 * D^8 * Q * H * U * M
  calc
    _ ≤ ∑ k ∈ Ico 1 Q, A * ((Q.gcd k : ℝ) * weight Q k) := by
      refine sum_le_sum fun k _ => ?_
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (signedMax_total hd hM hu hprod k z)
        (mul_nonneg (Nat.cast_nonneg H) (weight_nonneg Q k))).trans_eq (by unfold A; ring)
    _ ≤ A * (D * (Q * D)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hg (by unfold A; positivity)
    _ = _ := by unfold A; ring

theorem signedBlock_bound {l u m L R : ℕ} (hl : l ≤ u) (hu : u ≤ U) (hm : m ≤ M)
    (hU : U ≤ q) (hM : M ≤ q) (hL : L ≤ H) (z : ℕ) (b : ZMod Q)
    {F : Finset ℕ} (hF : F ⊆ Ico 1 Q) {D G : ℝ} (hD : 0 ≤ D) :
    ‖signedBlock (sites Q z l u m) z R L F D G b‖ ≤ signedRoof q Q z U M H b / R^2 := by
  rw [signedBlock,norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_natCast,Complex.norm_natCast,
    signedRoof,div_div,mul_comm ((R:ℝ)^2)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hF (fun k _ _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (weight_nonneg _ _)) (signedMax_nn _ _ _ _ _ _)))
  refine sum_le_sum fun k hk => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul (mul_le_mul ((progression_bound _ _).trans (by exact_mod_cast hL))
    (geometric (hF hk) L) (norm_nonneg _) (Nat.cast_nonneg _))
    (correlation_le hl hu hm hU hM z hD G _ _) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (weight_nonneg _ _))

end BeyondBox.CommonFrequency
