module

public import BeyondBox.Drift.Split

/-!
# Aggregating row bounds over a split at Xz
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Arc Endpoint Hyperbola
open Size hiding row
open scoped Topology

namespace Drift

variable {a h k : ℤ} {q d i j m n u v J : ℕ}
  {A B C L T X Y Z t z x y : ℝ}

theorem aggregate {s : Finset ℕ} {f w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hz : 0 < z) (hy : 0 < Y)
    (h₁ : ∑ u ∈ s, w u ≤ A) (h₂ : ∑ u ∈ s.filter (fun u : ℕ => (u:ℝ) ≤ X*z), w u ≤ A*z)
    (hs : ∀ u ∈ s, f u ≤ 1+Y*w u)
    (ht : ∀ u ∈ s, X*z < u → f u ≤ 1+(2*Y*z)*w u) :
    ∑ u ∈ s, f u ≤ (s.card:ℝ) + 3*Y*z*A := by
  have he (u) (hu : u ∈ s) :
      f u ≤ 1+(2*Y*z)*w u + Y*(if (u:ℝ) ≤ X*z then w u else 0) := by
    split
    · linarith only [hs u hu, show 0 ≤ (2*Y*z)*w u from mul_nonneg (by positivity) (hw u)]
    rename_i hg
    simpa using ht u hu (lt_of_not_ge hg)
  have hi := sum_le_sum he
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum,
    ← mul_sum,← sum_filter] at hi
  linarith only [hi,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*Y*z),
    mul_le_mul_of_nonneg_left h₂ hy.le]

def constrained (a h : ℤ) (q : ℕ) (T X Y t L : ℝ) (u : ℕ) :=
  (segmentN ⌊Y⌋₊).filter (fun v => congr a h q (u,v) ∧ band T X Y t L u v)

theorem oriented (r : Range Z C q) (ha : IsCoprime a (q:ℤ)) (hh : Split T L z)
    (hx : 0 < X) (hy : 0 < Y) (h : ℤ) (t : ℝ) :
    ∑ u ∈ largeRows q Z X, ((constrained a h q T X Y t L u).card:ℝ) ≤
      X/Z^54 + 3*Y*z*(X/q*g q) := by
  have hz := hh.pos
  apply le_trans _ (add_le_add_left (rare r hx.le) _)
  apply aggregate (w:=row q) (X:=X) (row_nn q) hz hy
  · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => row_nn _ _).trans
      (prefix_mass r.pos hx.le)
  · have hi : (largeRows q Z X).filter (fun u : ℕ => (u:ℝ) ≤ X*z) ⊆
        segmentN ⌊X*z⌋₊ := by
      intro u hu
      obtain ⟨hu,he⟩ := mem_filter.mp hu
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hu).1).1,Nat.le_floor he⟩
    refine (sum_le_sum_of_subset_of_nonneg hi fun _ _ _ => row_nn _ _).trans ?_
    exact (prefix_mass r.pos (show 0 ≤ X*z by positivity)).trans_eq (by ring)
  · intro u _
    apply along r.pos ha (fun v hv => (mem_filter.mp hv).2.1) hy.le
    intro v _ w hw
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans
      (on_segment hy.le (mem_filter.mp hw).1).2
  intro u hu he
  apply along r.pos ha (fun v hv => (mem_filter.mp hv).2.1) (by positivity)
  intro v hv w hw
  exact hh.diameter hx hy (on_segment hx.le (mem_filter.mp hu).1).2 he
    (mem_filter.mp hv).2.2 (mem_filter.mp hw).2.2

end Drift

end BeyondBox.Pairs
