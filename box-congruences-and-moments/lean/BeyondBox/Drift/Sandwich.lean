module

public import BeyondBox.Drift.Arcs

/-!
# Squeezing the true count between two grid counts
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

variable {p w : ℕ × ℕ}

variable {α s c δ ρ ε N : ℝ} {P : ℕ → Prop} {r : ℚ}

open Limit

theorem sandwich (hP : ArcTest α s (c/N) P) (hq : 0 < q)
    (hn : 0 < N) (hx : 0 < A) (hy : 0 < B) (ht : 0 < T)
    (he : T = ((q:ℝ)*α-a)*(A*N)*(B*N)) (hJ : 0 < J) (hw : 2*T/J < δ*(q/N))
    (hδ : 0 < δ) (hd : δ ≤ c/4) (hl : 2*c ≤ N)
    (hf : ∀ b : ℝ, c/2 ≤ b → b ≤ 2*c → ∀ t : ℝ,
      |actual a q J T (A*N) (B*N) t (b*(q/N))/N-b*(A*B)| ≤ ε) :
    |((rect P N A B).card:ℝ)/N-c*(A*B)| ≤ 2*δ*(A*B)+ε := by
  have hA := mul_pos hx hn
  have hB := mul_pos hy hn
  have hi (b : ℝ) (hb : b ≤ 2*c) (t : ℝ) :=
    exact_selection a t hA hB hJ ht
      (by rw [mul_div_left_comm]
          exact mul_le_of_le_one_right (Nat.cast_nonneg _) ((div_le_one hn).mpr (hb.trans hl)) :
        b*((q:ℝ)/N) ≤ q)
  have hu : selected a q J T (A*N) (B*N) (q*s+δ*(q/N)) ((c-2*δ)*(q/N)) ⊆
      rect P N A B := by
    intro p hp
    have hd' := (mem_filter.mp hp).1
    rw [domain,Hyperbola.strip_zero,Hyperbola.strip_zero] at hd'
    exact mem_filter.mpr ⟨hd',inner hP hq hA hB ht he hJ hw hp⟩
  have hv : rect P N A B ⊆
      selected a q J T (A*N) (B*N) (q*s-δ*(q/N)) ((c+2*δ)*(q/N)) := by
    intro p hp
    apply outer hP hA hB ht he hJ hw _ (mem_filter.mp hp).2
    rw [domain,Hyperbola.strip_zero,Hyperbola.strip_zero]
    exact (mem_filter.mp hp).1
  have hu' := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hu)) hn.le
  have hv' := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hv)) hn.le
  have hi₁ := hf (c-2*δ) (by linarith) (by linarith) (q*s+δ*(q/N))
  have hi₂ := hf (c+2*δ) (by linarith) (by linarith) (q*s-δ*(q/N))
  rw [hi _ (by linarith),abs_le] at hi₁ hi₂
  rw [abs_le]
  constructor <;> linarith only [hu',hv',hi₁,hi₂]

end Drift

end BeyondBox.Pairs
