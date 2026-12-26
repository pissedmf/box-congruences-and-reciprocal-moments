module

public import BeyondBox.Boundary.Removal

/-!
# Signed counts for intervals with arbitrary endpoints
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Spectrum

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

def integralCount (N : ℕ) (x a : ℝ) :=
  if 0 ≤ a then pair N 0 a x else -pair N a (-a) x

theorem hit_add (ha : a ≤ b) (hb : b ≤ c) (hc : c-a ≤ 1) (w : ℕ) (x : ℝ) :
    hit a (c-a) w x = hit a (b-a) w x + hit b (c-b) w x := by
  have he : inside x a (c-a) w ↔ inside x a (b-a) w ∨ inside x b (c-b) w := by
    simp only [inside,Set.mem_Ico]
    constructor
    · rintro ⟨z,hz⟩
      rcases lt_or_ge (x*w-z) b with h | h
      · exact Or.inl ⟨z,by constructor <;> linarith⟩
      exact Or.inr ⟨z,by constructor <;> linarith⟩
    rintro (⟨z,hz⟩ | ⟨z,hz⟩) <;> exact ⟨z,by constructor <;> linarith⟩
  have hd : inside x a (b-a) w → ¬inside x b (c-b) w := by
    rintro ⟨z,hz⟩ ⟨y,hy⟩
    have : z = y := Arc.unique hc (α:=x) (i:=w)
      ⟨hz.1,by linarith [hz.2]⟩ ⟨ha.trans hy.1,by linarith [hy.2]⟩
    subst y
    linarith [hz.2,hy.1]
  unfold hit
  split_ifs <;> grind

theorem pair_add (ha : a ≤ b) (hb : b ≤ c) (hc : c-a ≤ 1) (N : ℕ) (x : ℝ) :
    pair N a (c-a) x = pair N a (b-a) x + pair N b (c-b) x := by
  unfold pair totalHits
  simp_rw [hit_add ha hb hc,sum_add_distrib]

theorem signed (ha : |a| ≤ 1/4) (hb : |b| ≤ 1/4) (hab : a ≤ b) (N : ℕ) (x : ℝ) :
    pair N a (b-a) x = integralCount N x b - integralCount N x a := by
  rw [abs_le] at ha hb
  unfold integralCount
  by_cases hl : 0 ≤ a
  · rw [ite_eq_left hl,ite_eq_left (hl.trans hab)]
    have h := pair_add hl hab (by linarith) N x
    rw [sub_zero,sub_zero] at h
    linarith
  rw [ite_eq_right hl]
  by_cases hu : 0 ≤ b
  · rw [ite_eq_left hu]
    have h := pair_add (le_of_not_ge hl) hu (by linarith) N x
    rw [zero_sub,sub_zero] at h
    linarith
  rw [ite_eq_right hu]
  have h := pair_add hab (le_of_not_ge hu) (by linarith) N x
  rw [zero_sub,zero_sub] at h
  linarith

theorem hits_card (N : ℕ) (u p x : ℝ) :
    ((Limit.pairs (inside x u p) N).card:ℝ) = pair N u p x := by
  have he : Limit.pairs (inside x u p) N = (index N).filter fun i => inside x u p (gap i) := by
    ext ⟨i,j⟩
    rw [Limit.mem_pairs,mem_filter,index_mem]
    dsimp [gap]
    tauto
  rw [he,← sum_boole]
  rfl

end Spectrum

end BeyondBox.Pairs
