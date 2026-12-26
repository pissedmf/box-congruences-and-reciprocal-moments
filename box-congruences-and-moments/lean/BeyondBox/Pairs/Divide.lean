module

public import BeyondBox.Pairs.Oscillation

/-!
# Separating the small frequencies from the logarithmic bands
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

namespace Scale

variable (S : Scale) (m : Block)

def below (s : Finset ℤ) (i : ℕ) := s.filter (fun k : ℤ => |(k:ℝ)| ≤ S.top i)

def slice (s : Finset ℤ) (i : ℕ) :=
  (S.below s i).filter (fun k : ℤ => ¬ |(k:ℝ)| ≤ S.top (i+1))

theorem in_band (s : Finset ℤ) : Experiment.localized (S.band m) (S.slice s m.val) := by
  intro k hk
  obtain ⟨hk,hl⟩ := mem_filter.mp hk
  exact ⟨(mem_filter.mp hk).2,fun i => (S.small m i).trans (lt_of_not_ge hl)⟩

theorem telescope (s : Finset ℤ) (f : ℤ → ℂ) (r : ℕ) :
    ∑ k ∈ S.below s 0, f k = ∑ k ∈ S.below s r, f k +
      ∑ i ∈ Finset.range r, ∑ k ∈ S.slice s i, f k := by
  have he (i : ℕ) : ∑ k ∈ S.slice s i, f k =
      ∑ k ∈ S.below s i, f k - ∑ k ∈ S.below s (i+1), f k := by
    have hs : (S.below s i).filter (fun k : ℤ => |(k:ℝ)| ≤ S.top (i+1)) = S.below s (i+1) := by
      ext k
      simp only [below,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,
        fun h => ⟨⟨h.1,h.2.trans (S.top_anti i.le_succ)⟩,h.2⟩⟩
    rw [eq_sub_iff_add_eq,add_comm,← hs]
    exact sum_filter_add_sum_filter_not _ _ _
  simp_rw [he]
  rw [sum_range_sub' (fun i => ∑ k ∈ S.below s i, f k),add_sub_cancel]

open Octet

theorem split (s : Finset ℤ) (a : ℤ → ℂ) (x : ℝ)
    (hs : ∀ k ∈ s, |(k:ℝ)| ≤ S.P * exp S.q) :
    poly s a x = poly (S.below s 10001) a x + ∑ i : Block, poly (S.slice s i.val) a x := by
  have h : S.below s 0 = s := by
    apply filter_true_of_mem
    intro k hk
    simpa [top] using hs k hk
  have he := S.telescope s (fun k => a k * wave (k*x)) 10001
  rw [h,sum_range] at he
  exact he

end Scale

end BeyondBox.Pairs
