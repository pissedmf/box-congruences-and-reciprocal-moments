module

public import BeyondBox.RandomOscillation.Bounds
public import BeyondBox.RandomOscillation.Cover

/-!
# Averaging charged blocks and applying both digit estimates
-/

@[expose] public section

noncomputable section

open Finset Real MeasureTheory Filter
open scoped Classical

namespace BeyondBox.RandomOscillation

namespace Rates

variable {m J : ℕ} {p h b ρ M Δ χ C Q : ℝ} (r : Rates m p h b ρ M Δ χ)
  {W : Type*} [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]

/-- The two separate matrix inputs concern the very same omission event.
No independence assumption on columns is used. -/
structure ColumnBounds (ν : Measure W) (X : W → Fin (J * (r.l+1)) → ℝ)
    (t : Fin J → ℝ) (C Q : ℝ) : Prop where
  low : 0 ≤ Q
  high : Q ≤ m * r.N J
  rank : ∀ s : Finset (Fin J), (s.card : ℝ) ≤ 2 * r.η * J →
    ν.real {w | Survives s (X w) t} ≤ C ^ m * M ^ (m * (omissions r.l s).card) * exp (-h*Q)
  anti : ∀ s : Finset (Fin J), (s.card : ℝ) ≤ 2 * r.η * J →
    ν.real {w | Survives s (X w) t} ≤ exp (-b * r.N J * log m)

lemma envelope_of_blocks {X : W → Fin (J * (r.l+1)) → ℝ}
    {t : Fin J → ℝ} {F : W → ℝ} {bad : Finset (Fin J)} {a : W → Fin J → ℝ}
    (hC : 1 ≤ C) (hcol : r.ColumnBounds ν X t C Q)
    (hb : (bad.card : ℝ) ≤ r.η * J)
    (hf : ∀ w, 0 ≤ F w) (hfac : ∀ᵐ w ∂ν, F w ≤ ∏ j, a w j)
    (h0 : ∀ w j, 0 ≤ a w j) (h1 : ∀ w j, a w j ≤ 1)
    (hc : ∀ w j, j ∈ charges bad (X w) t → a w j ≤ exp (-r.d)) :
    (∫ w, F w ∂ν) ≤ r.envelope C J Q := by
  let e := exp (r.bound C J Q)
  let S := univ.filter (fun s : Finset (Fin J) => (s.card : ℝ) ≤ 2 * r.η * J)
  let A := fun s : Finset (Fin J) => {w | Survives s (X w) t}
  have hh : ∀ s ∈ S, ν.real (A s) * 1 ≤ e := by
    intro s hs
    rw [mul_one]
    have hs' := (mem_filter.mp hs).2
    exact r.pattern_bound hC hs' (hcol.rank s hs') (hcol.anti s hs')
  have hmaj : ∀ᵐ w ∂ν, F w ≤ e ∨ ∃ s ∈ S, w ∈ A s ∧ F w ≤ 1 := by
    filter_upwards [hfac] with w hw
    rcases charge_dichotomy r.d_pos.le hb (h0 w) (h1 w) (hc w) with hδ | ⟨s,hs,hx⟩
    · exact Or.inl (hw.trans (hδ.trans (r.many_charges hC hcol.low hcol.high)))
    · exact Or.inr ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩, hx,
        hw.trans (prod_le_one₀ (fun j _ => h0 w j) (fun j _ => h1 w j))⟩
  have he : 0 ≤ e := (exp_pos _).le
  have hi := integral_le_cover S A (fun _ => 1) he hf (fun _ => zero_le_one) hh hmaj
  have hs : S.card ≤ 2^J := by
    refine (card_le_univ _).trans ?_
    simp
  have hs' : (S.card : ℝ) ≤ 2^J := by exact_mod_cast hs
  rw [probReal_univ, one_mul] at hi
  exact hi.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hs' he)).trans
    (r.sum_cost C J Q))

end Rates

end BeyondBox.RandomOscillation
