module

public import BeyondBox.Height.Diagonal

/-!
# The fixed-pair truncation input is used once
-/

@[expose] public section

noncomputable section

open Filter Topology Set BoxMoments
open scoped Classical

namespace BeyondBox.Height

variable {Ω : Type*} {l : Filter Ω} {v : Ω → ℝ} {f g : Ω → ℝ} {a b : ℝ}

open Geometry Asymptotic

variable {κ : Type*} [Fintype κ] {r M p : ℕ} {σ C A B t : ℝ}
  {Y : Datum} {y : Y.Point} {c : κ → ℤ} {z : ℝ}

structure Arithmetic (pairs : Datum → Prop) (κ : Type*) [Fintype κ]
    (l : Filter Ω) (M : Ω → ℕ) (r : ℕ) (C σ t : ℝ) (f : Ω → ℝ) where
  Y : Datum
  allowed : pairs Y
  y : Ω → Y.Point
  general : Tendsto y l Y.generic
  A : ℝ
  positive : 0 < A
  B : ℝ
  read : ∀ᶠ w in l, ∃ (p : ℕ) (c : κ → ℤ), (M w:ℝ)^σ < p ∧
    (∀ i, (c i).natAbs ≤ M w ^ 2) ∧
    Nonempty (Evaluation Y (y w) (M w) p r c C A B t (f w))

variable {pairs : Datum → Prop} {q : Ω → ℕ}

theorem Arithmetic.negative (D : Arithmetic pairs κ l q r C σ t f)
    (hg : Gap κ C σ t r) (ht : 0 ≤ t)
    (hm : ∀ w, 0 < q w) (V : Truncated pairs) :
    Dominated l f (fun w => -1 * Real.log (q w)) := by
  obtain ⟨η,he,he'⟩ := exists_rat_btwn (one_div_pos.mpr D.positive)
  have heq : 0 < η := by exact_mod_cast he
  obtain ⟨E,hE⟩ := V D.Y D.allowed η heq
  refine ⟨E + (η + (r:ℝ) + 4 + r*t)*D.B,?_⟩
  filter_upwards [D.general.eventually hE,D.read] with w hw h
  obtain ⟨p,c,hp,hc,⟨R⟩⟩ := h
  exact R.negative hg ht (hm w) hp hc he ((lt_div_iff₀ D.positive).mp he').le hw

end BeyondBox.Height
