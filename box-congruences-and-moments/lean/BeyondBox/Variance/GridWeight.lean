module

public import BeyondBox.Variance.Fourth

/-!
# Weights on divisor grids in the difference of squares
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {N d m n w v : ℕ}

def root (d n : ℕ) : ℝ := if d ∣ n then 1/√n else 0

theorem root_nn (d n : ℕ) : 0 ≤ root d n := by unfold root; split <;> positivity

theorem split_root (hd : 0 < d) (m n : ℕ) :
    root d (m*n) ≤ ∑ i ∈ d.divisors, root i m * root (d/i) n := by
  have hh (i : ℕ) : 0 ≤ root i m * root (d/i) n :=
    mul_nonneg (root_nn _ _) (root_nn _ _)
  by_cases h : d ∣ m*n
  · obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp h
    have he : a ∈ (a*b).divisors := Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hd.ne'⟩
    refine le_trans ?_ (single_le_sum (fun i _ => hh i) he)
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_mul_pos_right hd)]
    simp only [root,h,ha,hb,↓reduceIte,Nat.cast_mul,sqrt_mul (by positivity :
      (0:ℝ) ≤ m),div_mul_div_comm,one_mul,le_refl]
  rw [root,ite_eq_right h]
  exact sum_nonneg fun i _ => hh i

theorem grid_weight (hd : 0 < d) (N : ℕ) :
    ∑ i ∈ segmentN N, ∑ j ∈ segmentN N, root d (i*j) ≤ 4*N*divs d/d := by
  have he : 4*(N:ℝ)*divs d/d = ∑ _i ∈ d.divisors, (4:ℝ)*N/d := by
    rw [sum_const,nsmul_eq_mul,divs]
    ring
  refine (sum_le_sum fun i (_ : i ∈ segmentN N) => sum_le_sum fun j (_ : j ∈ segmentN N) =>
    split_root hd i j).trans ?_
  simp_rw [sum_comm (s:=segmentN N) (t:=d.divisors)]
  rw [he]
  refine sum_le_sum fun i hi => ?_
  have hv := (Nat.mem_divisors.mp hi).1
  have hp := Nat.pos_of_dvd_of_pos hv hd
  have hq := Nat.div_pos (Nat.le_of_dvd hd hv) hp
  simp_rw [← mul_sum,← sum_mul]
  refine le_trans (mul_le_mul (roots_grid hp N) (roots_grid hq N)
    (sum_nonneg (fun j _ => root_nn _ j)) (by positivity)) ?_
  rw [div_mul_div_comm,← Nat.cast_mul,Nat.mul_div_cancel' hv,mul_mul_mul_comm,
    mul_self_sqrt (by positivity)]
  norm_num

def index (N : ℕ) := Limit.pairs (fun _ => True) N

def gap (i : ℕ × ℕ) := i.2^2 - i.1^2

theorem gap_range {i : ℕ × ℕ} (hi : i ∈ index N) : gap i ∈ segmentN (N^2) := by
  obtain ⟨a,b⟩ := i
  obtain ⟨ha,hb,hn,_⟩ := Limit.mem_pairs.mp hi
  exact seg.mpr ⟨Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hb (by decide)),
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_left hn _)⟩

theorem factor_bound (N : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ index N, f (gap i) ≤
      ∑ i ∈ segmentN (2*N), ∑ j ∈ segmentN (2*N), f (i*j) := by
  rw [← sum_product' ]
  refine inject (fun i => (i.2-i.1,i.2+i.1)) ?_ ?_ (fun _ _ => hf _) ?_
  · rintro ⟨a,b⟩ hi ⟨c,e⟩ hj he
    obtain ⟨_,hb,_,_⟩ := Limit.mem_pairs.mp hi
    obtain ⟨_,he',_,_⟩ := Limit.mem_pairs.mp hj
    simp only [Prod.mk.injEq] at he ⊢
    omega
  · rintro ⟨a,b⟩ hi
    obtain ⟨ha,hb,hn,_⟩ := Limit.mem_pairs.mp hi
    simp only [mem_coe,mem_product,seg]
    omega
  rintro ⟨a,b⟩ hi
  obtain ⟨_,hb,_,_⟩ := Limit.mem_pairs.mp hi
  simp [gap,Limit.diff hb]

theorem gap_weight (hd : 0 < d) (N : ℕ) :
    ∑ i ∈ index N, root d (gap i) ≤ 8*N*divs d/d := by
  refine ((factor_bound N _ (root_nn _)).trans (grid_weight hd (2*N))).trans ?_
  push_cast
  exact le_of_eq (by ring)

end Variance

end BeyondBox.Pairs
