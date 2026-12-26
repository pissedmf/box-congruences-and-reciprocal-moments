module

public import BeyondBox.Energy.Product

/-!
# The contribution of pairs with both reduced multipliers small
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {T R N d e f w v b i j k Z : ℕ}

def high (M R w v : ℕ) :=
  ∑ d ∈ segmentN M, ∑ e ∈ segmentN R, ∑ f ∈ segmentN R,
    atom w (d*e) * atom v (d*f)/(max e f : ℕ)

theorem price_pair (w v d e f : ℕ) :
    0 ≤ atom w (d*e) * atom v (d*f)/(max e f : ℕ) :=
  div_nonneg (mul_nonneg (atom_nn ..) (atom_nn ..)) (by positivity)

theorem high_nn (M R w v : ℕ) : 0 ≤ high M R w v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => price_pair ..

theorem reduced {M : ℕ} (hw : w ∈ segmentN M) (hv : 0 < v)
    (he : w/(w.gcd v) ≤ R) (hf : v/(w.gcd v) ≤ R) : ratio w v ≤ high M R w v := by
  let d := w.gcd v
  let e := w/d
  let f := v/d
  obtain ⟨hp,hl⟩ := seg.mp hw
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hp
  have h₁ : d ∣ w := Nat.gcd_dvd_left _ _
  have h₂ : d ∣ v := Nat.gcd_dvd_right _ _
  have hm : d ∈ segmentN M := seg.mpr ⟨hd,(Nat.le_of_dvd hp h₁).trans hl⟩
  have hi : e ∈ segmentN R := seg.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp h₁) hd,he⟩
  have hj : f ∈ segmentN R := seg.mpr ⟨Nat.div_pos (Nat.le_of_dvd hv h₂) hd,hf⟩
  unfold high
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => price_pair ..) hm)
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => price_pair ..) hi)
  refine le_trans ?_ (single_le_sum (fun _ _ => price_pair ..) hj)
  have ha : d*e = w := Nat.mul_div_cancel' h₁
  have hb : d*f = v := Nat.mul_div_cancel' h₂
  have hx : max w v = d * max e f := by rw [mul_max_of_nonneg _ _ (Nat.zero_le _),ha,hb]
  rw [ha,hb,atom,atom,ite_eq_left rfl,ite_eq_left rfl,ratio,hx,Nat.cast_mul,one_mul]
  change (d:ℝ) / _ ≤ _
  rw [← div_div,div_self (by positivity)]

theorem large_bound (M R N : ℕ) :
    ∑ i ∈ index N, ∑ j ∈ index N, high M R (gap i) (gap j) ≤
      32*(N:ℝ)^2*H (2*N)*H R^4 := by
  unfold high
  simp_rw [sum_comm (s:=index N) (t:=segmentN M),sum_comm (s:=index N) (t:=segmentN R),
    ← sum_div,← mul_sum,← sum_mul]
  refine (sum_le_sum (s:=segmentN M) fun d _ =>
    hardy (fun i => rep N (d*i)) (fun _ => rep_nn ..) R).trans ?_
  rw [← mul_sum]
  have he : ∑ d ∈ segmentN M, ∑ e ∈ segmentN R, rep N (d*e)^2 ≤
      8*(N:ℝ)^2*H (2*N)*H R^4 := by
    unfold rep
    simp_rw [sq (∑ _i ∈ index N, _),sum_mul_sum,sum_comm (s:=segmentN R) (t:=index N),
      sum_comm (s:=segmentN M) (t:=index N)]
    exact le_trans (sum_le_sum fun i hi => sum_le_sum fun _ _ =>
      diagonal_paid (seg.mp (gap_range hi)).1 M R _) (weighted_energy N R)
  linarith

end Variance

end BeyondBox.Pairs
