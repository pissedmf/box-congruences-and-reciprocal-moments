module

public import BeyondBox.CommonFrequency.SignedDomain

/-!
# Reality and target-wise expansion of the filtered correlation
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {Q : ℕ} [NeZero Q]

theorem correlation_real (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ZMod Q)
    (D G : ℝ) (t : ZMod Q) :
    conj (correlation s p D G t) = correlation s p D G t := by
  simp only [correlation,map_sum,map_mul,starRingEnd_self_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [apart,apart,abs_sub_comm (j.1:ℝ),Nat.gcd_comm j.1 i.1,below]
  split_ifs <;> simp [mul_comm]

theorem signedBlock_real (s : Finset (ℕ × ℕ)) (z R L : ℕ) (F : Finset ℕ)
    (D G : ℝ) (b : ZMod Q) :
    conj (signedBlock s z R L F D G b) = signedBlock s z R L F D G b := by
  simp only [signedBlock,map_div₀,map_sum,map_mul,correlation_real,Complex.conj_ofReal,
    map_pow,map_natCast]

def targetSum (w : Finset ℕ) (p : ℕ × ℕ → ZMod Q) (t : ZMod Q) (i : ℕ) : ℂ :=
  ∑ u ∈ w, char (p (i,u) * t)

theorem target_pairs (J w : Finset ℕ) (p : ℕ × ℕ → ZMod Q) (D G : ℝ) (t : ZMod Q) :
    correlation (J ×ˢ w) p D G t =
      ∑ i ∈ J, ∑ j ∈ J, apart D i j * below G (i.gcd j) *
        targetSum w p t i * conj (targetSum w p t j) := by
  simp only [correlation,sum_product,targetSum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum (s := w) (f := fun u => char (p (i,u)*t)),sum_mul]
  exact sum_congr rfl fun _ _ => by rw [mul_sum]

end BeyondBox.CommonFrequency
