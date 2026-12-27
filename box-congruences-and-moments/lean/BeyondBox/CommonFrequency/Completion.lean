module

public import BeyondBox.CommonFrequency.Fourier

/-!
# Completion with a single harmonic majorant for all interval cutoffs
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q Q : ℕ} [NeZero q] [NeZero Q] {α : Type*}

/-- One envelope for the transforms of all intervals of length at most `q`. -/
def tariff (k : ZMod q) : ℝ :=
  if k = 0 then 1 else weight q k.val / q

omit [NeZero q] in
theorem tariff_nonneg (k : ZMod q) : 0 ≤ tariff k := by
  unfold tariff
  split
  · norm_num
  · exact div_nonneg (weight_nonneg _ _) (Nat.cast_nonneg q)

def fee (q : ℕ) : ℝ := 1 + height q

theorem fee_nn (q : ℕ) : 0 ≤ fee q := add_nonneg zero_le_one (hp _)

theorem tariff_total (q : ℕ) [NeZero q] : ∑ k : ZMod q, tariff k ≤ fee q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod q)),sum_nonzero,
      show tariff (0 : ZMod q) = 1 by simp [tariff],add_comm]
  apply add_le_add_right
  have h (i : ℕ) (hi : i ∈ Ico 1 q) : tariff (i : ZMod q) = weight q i / q := by
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    have hn : (i : ZMod q) ≠ 0 := by
      intro e
      have := congrArg ZMod.val e
      rw [ZMod.val_natCast_of_lt hr,ZMod.val_zero] at this
      omega
    rw [tariff,ite_eq_right hn,ZMod.val_natCast_of_lt hr]
  rw [sum_congr rfl h,← sum_div]
  exact (div_le_iff₀ hq).mpr ((total q).trans_eq (mul_comm _ _))

theorem progression_bound (k : ZMod q) (L : ℕ) : ‖progression k L‖ ≤ L := by
  refine (norm_sum_le _ _).trans ?_
  simp [unit,segment_card]

theorem geometric_bound {k : ZMod q} (hk : k ≠ 0) (L : ℕ) :
    ‖progression k L‖ ≤ weight q k.val := by
  have hv : k.val ∈ Ico 1 q := mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr
    (fun h => hk (by rw [← ZMod.natCast_zmod_val k,h,Nat.cast_zero])),k.val_lt⟩
  simpa using geometric hv L

def transfer (y : ZMod q) (L : ℕ) (k : ZMod q) : ℂ :=
  progression k L * char (k * y) / q

theorem transfer_le {L : ℕ} (hL : L ≤ q) (y k : ZMod q) :
    ‖transfer y L k‖ ≤ tariff k := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [transfer,norm_div,norm_mul,Complex.norm_natCast,unit,mul_one,tariff]
  split
  · rw [div_le_iff₀ hq,one_mul]
    exact (progression_bound k L).trans (by exact_mod_cast hL)
  · exact div_le_div_of_nonneg_right (geometric_bound ‹_› _) hq.le

theorem completed_hits (x y : ZMod q) (L : ℕ) :
    hits x L y = ∑ k : ZMod q, transfer y L k * char (-k * x) := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  apply mul_left_cancel₀ hq
  rw [hits_fourier,mul_sum]
  exact sum_congr rfl fun k _ => by unfold transfer; field_simp

/-- Weighted Cauchy allows one to keep a single logarithm per factor. -/
theorem cauchy {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, w i * x i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * (x i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * x i)
  simpa only [← mul_assoc,← sq,mul_pow,Real.sq_sqrt (hw _)] using h

theorem completion_bound {L : ℕ} (hL : L ≤ q) (y : ZMod q) (A : ZMod q → ℂ) :
    ‖∑ k : ZMod q, transfer y L k * A k‖ ^ 2 ≤
      fee q * ∑ k : ZMod q, tariff k * ‖A k‖ ^ 2 := by
  have h := (norm_sum_le _ _).trans (sum_le_sum (s := univ) fun k _ =>
    (norm_mul (transfer y L k) (A k)).le.trans
      (mul_le_mul_of_nonneg_right (transfer_le hL y k) (norm_nonneg _)))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    ((cauchy univ tariff (fun k => ‖A k‖) tariff_nonneg).trans
      (mul_le_mul_of_nonneg_right (tariff_total q)
        (sum_nonneg fun k _ => mul_nonneg (tariff_nonneg k) (sq_nonneg _))))

end BeyondBox.CommonFrequency
