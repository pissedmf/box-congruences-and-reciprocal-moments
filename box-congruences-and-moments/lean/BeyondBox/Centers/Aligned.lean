module

public import BeyondBox.Centers.Chunks

/-!
# Aggregating the square costs across one aligned level
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Centers

variable {α θ μ A B C L U V X Y W p s u y x t β δ ε κ K a b : ℝ}
variable {d h i j k m n q w N M R D T E : ℕ}

theorem Loss.mono (hl : Loss m N B) (hn : n ≤ N) : Loss m n B :=
  ⟨hl.one,fun d hd h => hl.divisors d hd (h.trans (Nat.mul_le_mul_left m hn))⟩

theorem Quality.cap_mono (ha : Quality α θ A) (m : ℕ) (hn : n ≤ N) :
    cap θ A m n ≤ cap θ A m N := by
  have := ha.one
  unfold cap
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (by exact_mod_cast hn)
    (by linarith [ha.small])) (by positivity)

theorem partial_squares (ha : Quality α θ A) (hm : 0 < m) (hn : 0 < n)
    (hn' : n ≤ N) (hl : Loss m N B) (hb : H N ≤ B) :
    ∑ h ∈ segmentN m, major α n h^2 ≤ 23353*B^4*(n:ℝ)^2*(m+cap θ A m N^2) := by
  have hb' : H n ≤ B := by
    refine le_trans ?_ hb
    unfold H
    refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => by positivity
    exact fun i hi => seg.mpr ⟨(seg.mp hi).1,(seg.mp hi).2.trans hn'⟩
  exact (major_squares ha hm hn (hl.mono hn') hb').trans (mul_le_mul_of_nonneg_left
    (by gcongr; exact (ha.cap_pos hm hn).le; exact ha.cap_mono m hn') (by positivity))

theorem aligned (α : ℝ) (h : ℕ) (hn : n ≤ N) (he : q*n=N) :
    ∑ k ∈ range q, ‖sumAt (chunk index (k*n) n) (delta α) h‖^2 ≤
      5*((q:ℝ)^2*major (2*α) n h^2 + major (2*α) N h^2) := by
  have hx := sum_le_sum (s:=range q) (fun k hk =>
    quadratic_cost ((Nat.mul_le_mul_right n (mem_range.mp hk).le).trans he.le) hn α h)
  rw [sum_const,card_range,nsmul_eq_mul] at hx
  exact hx.trans (by nlinarith [sq_nonneg ((q:ℝ)*major (2*α) n h-major (2*α) N h)])

theorem level_squares (ha : Quality α θ A) (hm : 0 < m) (hN : 0 < N)
    (hl : Loss m N B) (hb : H N ≤ B) (he : q*n=N) :
    ∑ h ∈ segmentN m, ∑ k ∈ range q, ‖sumAt (chunk index (k*n) n) (delta α) h‖^2 ≤
      233530*B^4*(N:ℝ)^2*(m+cap θ (2*A) m N^2) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at he; omega
  have hn' : n ≤ N := Nat.le_of_dvd hN ⟨q,by rw [mul_comm,he]⟩
  have hf := sum_le_sum (s:=segmentN m) fun h _ => aligned α h hn' he
  rw [← mul_sum,sum_add_distrib,← mul_sum] at hf
  refine hf.trans ((mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (partial_squares ha.double hm hn hn' hl hb) (sq_nonneg (q:ℝ)))
      (major_squares ha.double hm hN hl hb)) (by norm_num : (0:ℝ)≤5)).trans_eq ?_)
  rw [← he,Nat.cast_mul]
  ring

end Centers

end BeyondBox.Pairs
