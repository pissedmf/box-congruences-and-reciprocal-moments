module

public import BeyondBox.Intervals.Sides

/-!
# Every choice of endpoints by a pair of strictly nested arcs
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

variable {S : ℕ → ℝ} {Q : ℕ → Prop}

def counted (N : ℕ) (Q : ℕ → Prop) : ℝ := (Limit.pairs Q N).card

theorem inclusion {P Q : ℕ → Prop} (N : ℕ) (h : ∀ w, P w → Q w) :
    counted N P ≤ counted N Q := by
  apply Nat.cast_le.mpr
  refine card_le_card ?_
  rintro ⟨i,j⟩ hi
  rw [Limit.mem_pairs] at hi ⊢
  exact ⟨hi.1,hi.2.1,hi.2.2.1,h _ hi.2.2.2⟩

theorem sandwich (hp : 0 < p) (hδ : 0 < δ)
    (h : Limit.ArcTest x (a*p) ((b-a)*p) Q) (N : ℕ) :
    pair N ((a+δ)*p) ((b-δ-(a+δ))*p) x ≤ counted N Q ∧
    counted N Q ≤ pair N ((a-δ)*p) ((b+δ-(a-δ))*p) x := by
  rw [← hits_card,← hits_card]
  have he := mul_pos hδ hp
  constructor
  · apply inclusion
    rintro w ⟨z,hz⟩
    exact h.includes w ⟨z,by constructor <;> linarith [hz.1,hz.2]⟩
  apply inclusion
  intro w hw
  obtain ⟨z,hz⟩ := h.excludes w hw
  exact ⟨z,by constructor <;> linarith [hz.1,hz.2]⟩

def Room (a b p : ℝ) := p ≤ 1/8 ∧ |a*p| ≤ 1/8 ∧ |b*p| ≤ 1/8

theorem All.arcs (h : All x S) (hab : a < b) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, 0 < p → p⁻¹ ≤ S N → Room a b p →
    ∀ Q, Limit.ArcTest x (a*p) ((b-a)*p) Q →
      |counted N Q/(N^2*p)-(b-a)/2| < ε := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min (half_pos he)
    (lt_min (by norm_num : (0:ℝ)<1) (half_pos (sub_pos.mpr hab))))
  obtain ⟨hε,h₁,h₂⟩ := (show δ < ε/2 ∧ δ < 1 ∧ δ < (b-a)/2 by
    simpa only [lt_min_iff] using hδ')
  have ha : a+δ ≤ b-δ := by linarith
  have hb : a-δ ≤ b+δ := by linarith
  filter_upwards [h.half_open ha (half_pos he),h.half_open hb (half_pos he)] with
    N hl hu p hp hs hr Q hQ
  obtain ⟨hq,hu',hv'⟩ := hr
  rw [abs_le] at hu' hv'
  have hd := mul_lt_mul_of_pos_right h₁ hp
  have ht := mul_pos hδ hp
  have hm := hl p hp hs (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith)
  have hn := hu p hp hs (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith)
  have hh := sandwich hp hδ hQ N
  have h₀ : 0 ≤ (N:ℝ)^2*p := by positivity
  rw [abs_lt] at hm hn ⊢
  constructor <;> linarith [div_le_div_of_nonneg_right hh.1 h₀,div_le_div_of_nonneg_right hh.2 h₀]

end Spectrum

end BeyondBox.Pairs
