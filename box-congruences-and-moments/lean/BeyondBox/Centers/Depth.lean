module

public import BeyondBox.Centers.Cutoff

/-!
# One integer controls every inverse-distance cutoff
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

def Short (α : ℝ) (N E : ℕ) :=
  ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ (N:ℝ)/E ∧ ∃ z : ℤ, |α*d-z| ≤ 2/((N:ℝ)*E)

def depth (α : ℝ) (N : ℕ) := Nat.findGreatest (Short α N) N

theorem depth_le (α : ℝ) (N : ℕ) : depth α N ≤ N := Nat.findGreatest_le _

theorem shallow (he : 0 < E) (h : E ≤ depth α N) : Short α N E := by
  have hd : Short α N (depth α N) := Nat.findGreatest_of_ne_zero rfl (he.trans_le h).ne'
  obtain ⟨d,hd,he',z,hz⟩ := hd
  have hn := he.trans_le (h.trans (depth_le α N))
  exact ⟨d,hd,he'.trans (by gcongr),z,hz.trans (by gcongr)⟩

theorem depth_lt (α : ℝ) (N : ℕ) : ¬Short α N (depth α N+1) := by
  intro h
  have hp : 0 < ((depth α N+1:ℕ):ℝ) := by positivity
  have hm : depth α N+1 ≤ N := by
    obtain ⟨d,hd,hd',_⟩ := h
    have he := (one_le_div hp).mp ((show (1:ℝ) ≤ d by exact_mod_cast hd).trans hd')
    exact_mod_cast he
  exact (lt_irrefl _) (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_findGreatest hm h) :
    depth α N < depth α N)

def near (i : ℕ) (x : ℝ) := if 2 ≤ i ∧ ∃ z : ℤ, x-z ∈
    Set.Ico (-1/(i:ℝ)) (-1/i+2/i) then (1:ℝ) else 0

theorem layer (α : ℝ) (hi : i ∈ segmentN N) :
    ∑ u ∈ segmentN N, near i (α*u) ≤ 9*((depth α N:ℝ)+1)*N/i := by
  obtain ⟨hi',hiN⟩ := seg.mp hi
  have hp : 0 < (i:ℝ) := by positivity
  have hN : 0 < (N:ℝ) := by exact_mod_cast hi'.trans_le hiN
  have hle : (i:ℝ) ≤ N := by exact_mod_cast hiN
  by_cases h : 2 ≤ i
  · have hc : (2:ℝ)/i ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast h)
    have ha : ∑ u ∈ segmentN N, near i (α*u) = count α (-1/i) (2/i) N := by
      simp only [near,h,true_and,Arc.count,hits,inside,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      rfl
    rw [ha]
    let E : ℝ := (depth α N:ℝ)+1
    have he : 1 ≤ E := by unfold E; simp
    have hl : 1 ≤ E*N/i := (one_le_div hp).mpr
      (hle.trans (le_mul_of_one_le_left hN.le he))
    by_contra! hf
    have hx : 7*(E*N/i) < |count α (-1/i) (2/i) N - N*(2/(i:ℝ))| := by
      refine lt_of_lt_of_le ?_ (le_abs_self _)
      change 9*E*N/i < _ at hf
      field_simp at hf ⊢
      nlinarith
    obtain ⟨r,hr,hz⟩ := short hl (by positivity) hc hx
    have he' : 0 < E := by linarith
    apply depth_lt α N
    refine ⟨r.den,r.den_pos,?_,r.num,?_⟩
    · rw [Nat.cast_add,Nat.cast_one]
      refine hr.trans ?_
      change _ ≤ (N:ℝ)/E
      field_simp
      exact hle
    · rw [Nat.cast_add,Nat.cast_one]
      refine hz.trans_eq ?_
      change _ = 2/(N*E)
      field_simp
  simp only [near,h,false_and,↓reduceIte,sum_const_zero]
  positivity

end Centers

end BeyondBox.Pairs
