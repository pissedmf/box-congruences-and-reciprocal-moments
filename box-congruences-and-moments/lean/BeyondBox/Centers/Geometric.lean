module

public import BeyondBox.Centers.Chord

/-!
# An integer layer bound for each geometric progression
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

theorem kernel_mono (x : ℝ) (hle : N ≤ M) : kernel N x ≤ kernel M x := by
  refine add_le_add le_rfl ?_
  have hs : segmentN N ⊆ segmentN M := Icc_subset_Icc le_rfl hle
  exact sum_le_sum_of_subset_of_nonneg hs fun i _ _ => by unfold near; split <;> norm_num

theorem major_mono (α : ℝ) (h : ℕ) (hle : N ≤ M) :
    major α N h ≤ major α M h := by
  refine add_le_add (Nat.cast_le.mpr hle) ?_
  have hs : segmentN N ⊆ segmentN M := Icc_subset_Icc le_rfl hle
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
    (zero_le_one.trans (kernel_one ..)))).trans ?_
  exact sum_le_sum fun _ _ => kernel_mono _ hle

theorem close_le_kernel (h : (N:ℝ)*|x-round x| < 1) : (N:ℝ) ≤ kernel N x := by
  have he (i : ℕ) (hi : i ∈ segmentN N) :
      (1:ℝ) ≤ near i x + if i = 1 then 1 else 0 := by
    obtain ⟨hi,hN⟩ := seg.mp hi
    by_cases hh : i = 1
    · simp [near,hh]
    have hb : (i:ℝ)*|x-round x| < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) (abs_nonneg _)) h
    have hp : 0 < (i:ℝ) := by positivity
    have ht : |x-round x| < 1/(i:ℝ) := (lt_div_iff₀ hp).mpr (by linarith)
    have hw : ∃ z : ℤ, x-z ∈ Set.Ico (-1/(i:ℝ)) (-1/i+2/i) := by
      refine ⟨round x,?_⟩
      rw [show -1/(i:ℝ)+2/i=1/i by ring,neg_div,Set.mem_Ico]
      exact ⟨(abs_lt.mp ht).1.le,(abs_lt.mp ht).2⟩
    simp only [near,show 2 ≤ i by omega,hw,and_self,hh,↓reduceIte,add_zero,le_refl]
  have hh := sum_le_sum he
  rw [sum_const,segment_card,nsmul_eq_mul,mul_one,sum_add_distrib,sum_ite_eq'] at hh
  rw [kernel,add_comm]
  exact hh.trans (add_le_add le_rfl (by split <;> norm_num))

theorem geometric (x : ℝ) (hn : n ≤ N) :
    ‖∑ i ∈ range n, e (x*i)‖ ≤ kernel N x := by
  let R := ‖∑ i ∈ range n, e (x*i)‖
  have ha : R ≤ (N:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using (Nat.cast_le.mpr hn : (n:ℝ) ≤ N)
  by_contra! he
  change kernel N x < R at he
  have hh := (kernel_one N x).trans_lt he
  have hf := Nat.ceil_lt_add_one (zero_le_one.trans hh.le)
  have hg : (⌈R⌉₊:ℝ)*|x-round x| < 1 := by
    have ht : 2*R*|x-round x| ≤ 1 := geom_bound x n
    rcases (abs_nonneg (x-round x)).eq_or_lt with hz | hz
    · rw [← hz,mul_zero]; norm_num
    exact (mul_lt_mul_of_pos_right (by linarith : (⌈R⌉₊:ℝ)<2*R) hz).trans_le ht
  exact he.not_ge ((Nat.le_ceil R).trans
    ((close_le_kernel hg).trans (kernel_mono _ (Nat.ceil_le.mpr ha))))

theorem translated (x y : ℝ) (hn : n ≤ N) :
    ‖∑ i ∈ range n, e (y+x*i)‖ ≤ kernel N x := by
  simp_rw [e_add]
  rw [← mul_sum,norm_mul,e_norm,one_mul]
  exact geometric x hn

end Centers

end BeyondBox.Pairs
