module

public import BeyondBox.MarkedComparison.Location
public import BeyondBox.MarkedComparison.Application

/-!
# Uniform analytic inputs for both ranges of the search
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Real

namespace Layout

variable {κ ι γ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ] [Fintype ι]
    {D : Layout κ} {J : Option κ → Finset ℕ} {s : ℤ} {X K w : ℕ} {t : Tag}
    {G : Location D X K w} {V : Ambient J s X} {P : ℝ}

/-- In this form the analytic inputs see the common shifted windows and
the possible dyadic sizes, with no dependence on the cells or the search. -/
structure Literature (ι : Type*) [Fintype ι]
    (G : Location D X K w) (V : Ambient J s X) (P : ℝ) where
  θ : ℝ
  κ₀ : ℝ
  C : ℝ
  B : ℝ
  start : ℝ
  order : ℕ
  rate : ℝ
  err : ℕ → ℝ
  pos : 0 < P
  base : 1 ≤ start
  level : 1 < w^order
  lower : ∀ u, start ≤ D.lower u
  admissible : ∀ x ∈ starts V.origin V.windows,
    C * log (log x) ≤ start ∧ 16 * start ≤ (log x)^κ₀ ∧
    (log x)^B ≤ (w:ℝ) ∧ (w:ℝ) ≤ exp ((log x)^(1-κ₀)) ∧
    exp ((log x)^θ) ≤ D.Y ∧ ∀ u, D.upper u ≤ (log x)^θ
  prime : ∀ x ∈ starts V.origin V.windows,
    Published (Option ι) s x θ κ₀ C B (rate * x) (Fintype.card (Option ι))
  bv : ∀ n < G.divisions, (∃ u, D.lower u < log ((2*2^n : ℕ):ℝ)) →
    Distribution (2^n) (w^order) (err n)
  budget : ∀ n < G.divisions, (∃ u, D.lower u < log ((2*2^n : ℕ):ℝ)) →
    (1 + 4 * (1 + 4 * log (w^order : ℕ)) * (1 + log (w^order : ℕ))) * err n ≤
      (((2^n : ℕ):ℝ)*(1/P)/2)*log 2

namespace Literature

variable (H : Literature ι G V P) (A : (D.search K).Labels t (Option ι))
    (I : Partition.Intervals J ((D.search K).coord t.1) γ)
    (hI : ∀ y, ∀ c ∈ I.cells y, I.upper y c ≤ V.ceiling ((D.search K).coord t.1))
    (hk : Fintype.card (Option ι) = K)
    {F : ℝ} (hF : 0 ≤ F) (hC : ∀ y, ((I.cells y).card:ℝ) ≤ F)

def external : Chart.External (G.geometry V A I hI hk hF hC) P where
  θ := H.θ
  κ₀ := H.κ₀
  C := H.C
  B := H.B
  start := H.start
  order := H.order
  rate := H.rate
  err := H.err
  pos := H.pos
  base := H.base
  level := H.level
  lower := fun i => (H.lower _).trans (D.band_index A i).2.1
  admissible := by
    intro x hx
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := H.admissible x hx
    exact ⟨h₁,h₂,h₃,h₄,h₅,fun i => (D.band_index A i).2.2.trans (h₆ _)⟩
  prime := H.prime
  bv := fun n hn => H.bv n (mem_range.mp (mem_filter.mp hn).1)
    ⟨_,Location.selected_piece A (mem_filter.mp hn).2⟩
  budget := fun n hn => H.budget n (mem_range.mp (mem_filter.mp hn).1)
    ⟨_,Location.selected_piece A (mem_filter.mp hn).2⟩

structure Precision (F Z : ℝ) : Prop where
  cells : F ≤ Z
  period : 1 + log (MarkedComparison.period (Fintype.card (Option ι)) X) ≤ Z
  pieces : (G.divisions:ℝ) ≤ Z
  nonneg : 0 ≤ H.rate
  prime : H.rate * (V.origin * 2^V.windows) ≤ X / P^2
  factorial : (4 * (1 + 4 * log w)) ^ 4 / 2^H.order ≤ 1/P

theorem precision {Z : ℝ} (h : H.Precision F Z) :
    (H.external A I hI hk hF hC).Precision Z :=
  ⟨h.cells,h.period,h.pieces,h.nonneg,h.prime,h.factorial⟩

end Literature

end Layout

end BeyondBox.MarkedComparison
