module

public import BeyondBox.CommonFrequency.Phase

/-!
# A maximal bound over unit multipliers at fixed modulus
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q Q U M H : ℕ} {D : ℝ} [NeZero Q]

def roof (q Q z U M H : ℕ) [NeZero Q] (b : ZMod Q) : ℝ :=
  (∑ k ∈ Ico 1 Q, (H : ℝ) * weight Q k * majorant (q+1) Q z U M k b) / (Q : ℝ)^2

theorem roof_nn (q z U M H : ℕ) (b : ZMod Q) : 0 ≤ roof q Q z U M H b :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (weight_nonneg _ _)) (majorant_nn _ _ _ _ _ _ _))
    (sq_nonneg _)

theorem roof_dominates {l u m L : ℕ} (hl : l ≤ u) (hu : u ≤ U) (hm : m ≤ M)
    (hU : U ≤ q) (hM : M ≤ q) (hL : L ≤ H) (z : ℕ) (b : ZMod Q) :
    variance (occupancy (sites Q z l u m) z b) (((sites Q z l u m).card : ℝ) / Q) L ≤
      roof q Q z U M H b := by
  rw [class_energy,roof,sum_nonzero]
  refine div_le_div_of_nonneg_right (sum_le_sum fun k hk => ?_) (sq_nonneg _)
  have hp : ‖progression (k : ZMod Q) L‖ ^ 2 ≤ (H : ℝ) * weight Q k := by
    rw [sq]
    exact mul_le_mul ((progression_bound _ _).trans (by exact_mod_cast hL))
      (geometric hk L) (norm_nonneg _) (Nat.cast_nonneg _)
  refine mul_le_mul hp ?_ (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (weight_nonneg _ _))
  have h := sites_energy (invPhase Q z k) (fun _ => 1) b hl hu hm
    (Nat.lt_succ_of_le hU) (Nat.lt_succ_of_le hM) Q z
  refine le_trans (le_of_eq ?_) h
  simp only [energy,sound,one_mul,invPhase]
  congr 2
  exact sum_congr rfl fun i _ => congrArg char (by ring)

theorem majorant_total (hd : Loss q D) (hM : M ≤ q) (hu : M ≤ U)
    (hprod : U*M ≤ 2*Q) (k z : ℕ) :
    ∑ b : ZMod Q, majorant (q+1) Q z U M k b ≤
      20 * D^5 * Q * U * M * (Q.gcd k : ℝ) := by
  have hf := hd.logs (q+1) (loss_room q)
  have h := maximal_sum (sites Q z 0 U M) (invPhase Q z k) (idx (q+1)) (loc (q+1))
    (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) (fun _ _ => le_rfl) (by simp)
  refine h.trans ?_
  refine (mul_le_mul (pow_le_pow_left₀ (fee_nn _) hf 4)
    (mul_le_mul_of_nonneg_left (upper_collisions hd hM hu hprod k z) (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (collisions_nn _ _ _ (fun _ => zero_le_one)))
    (by positivity)).trans_eq ?_
  ring

theorem roof_total (hd : Loss q D) (hQ : Q ≤ q) (hM : M ≤ q) (hu : M ≤ U)
    (hprod : U*M ≤ 2*Q) (H z : ℕ) :
    ∑ b : ZMod Q, roof q Q z U M H b ≤ 20 * D^7 * H * U * M := by
  have hq : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hn := hd.nn
  have hg : ∑ k ∈ Ico 1 Q, (Q.gcd k : ℝ) * weight Q k ≤ D * (Q * D) :=
    (gcd_total (NeZero.pos Q)).trans (mul_le_mul (hd.small hQ)
      (mul_le_mul_of_nonneg_left (hd.harmonic hQ) (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (hp _)) hn)
  unfold roof
  rw [← sum_div,div_le_iff₀ (by positivity : (0 : ℝ) < Q^2),sum_comm]
  let A := 20 * D^5 * Q * H * U * M
  calc
    _ ≤ ∑ k ∈ Ico 1 Q, A * ((Q.gcd k : ℝ) * weight Q k) := by
      refine sum_le_sum fun k _ => ?_
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (majorant_total hd hM hu hprod k z)
        (mul_nonneg (Nat.cast_nonneg H) (weight_nonneg Q k))).trans_eq (by unfold A; ring)
    _ ≤ A * (D * (Q * D)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hg (by unfold A; positivity)
    _ = _ := by unfold A; ring

end BeyondBox.CommonFrequency
