module

public import BeyondBox.Obstruction.Transition

/-!
# Critical ranks without an assumption of monotonicity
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

variable {F : ℝ → ℝ → Prop} {yes : Bool}

structure ScaleLaw (F : ℝ → ℝ → Prop) : Prop where
  from_all : ∀ {x t}, lawAt x t → F x t
  centered : ∀ {x t}, F x t → Centered x t

theorem ordered_scale : ScaleLaw Ordered := ⟨lawAt.ordered,Ordered.center⟩

theorem centered_scale : ScaleLaw Centered := ⟨lawAt.center,fun h => h⟩

def failures (F : ℝ → ℝ → Prop) (t : ℝ) := {x ∈ Set.Icc (0:ℝ) 1 | ¬F x t}

def scales (F : ℝ → ℝ → Prop) (x : ℝ) := insert 0 {s | 0 < s ∧ s < 2 ∧ F x s}

def level (F : ℝ → ℝ → Prop) (t : ℝ) :=
  {x ∈ Set.Icc (0:ℝ) 1 | sSup (scales F x) = t}

def outcome (F : ℝ → ℝ → Prop) (t : ℝ) (yes : Bool) :=
  {x ∈ Set.Icc (0:ℝ) 1 | Irrational x ∧ exponent x = nu t ∧
    (∀ s, 0 < s → s < t → F x s) ∧ (∀ s, t < s → s < 2 → ¬F x s) ∧ (F x t ↔ yes)}

theorem bounded_scales (F : ℝ → ℝ → Prop) (x : ℝ) : BddAbove (scales F x) := by
  refine ⟨2,?_⟩
  rintro s (rfl | hs)
  · norm_num
  exact hs.2.1.le

theorem after (ht : 0 < t) (hs : t < s) (hs' : s < 2) :
    level F t ⊆ failures F s := by
  rintro x ⟨hx,he⟩
  refine ⟨hx,fun hh => hs.not_ge ?_⟩
  exact (le_csSup (bounded_scales F x) (Set.mem_insert_of_mem _ ⟨ht.trans hs,hs',hh⟩)).trans_eq he

theorem outcome_level (ht : 0 < t) (ht' : t < 2) : outcome F t yes ⊆ level F t := by
  rintro x ⟨hx,_,_,hb,ha,_⟩
  refine ⟨hx,csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨0,Set.mem_insert _ _⟩ ?_ ?_⟩
  · rintro s (rfl | hs)
    · exact ht.le
    exact le_of_not_gt (fun h => ha s h hs.2.1 hs.2.2)
  · intro w hw
    obtain ⟨s,hs,hst⟩ := exists_between (max_lt ht hw)
    obtain ⟨hs₀,hs'⟩ := max_lt_iff.mp hs
    exact ⟨s,Or.inr ⟨hs₀,hst.trans ht',hb s hs₀ hst⟩,hs'⟩

theorem from_boundary (hf : ScaleLaw F) : boundarySet t yes ⊆ outcome F t yes := by
  rintro x ⟨hx,hi,he,hb,ha,h⟩
  refine ⟨hx,hi,he,fun s hp hs => hf.from_all (hb s hp hs),
    fun s hp hs hx' => ha s hp hs (hf.centered hx'),?_⟩
  cases yes
  · exact iff_of_false (fun hh => h (hf.centered hh)) (by simp)
  · exact iff_of_true (hf.from_all h) rfl

theorem fails_boundary (hf : ScaleLaw F) : boundarySet t false ⊆ failures F t := by
  rintro x ⟨hx,_,_,_,_,h⟩
  exact ⟨hx,fun hv => h (hf.centered hv)⟩

end Spectrum

end BeyondBox.Pairs
