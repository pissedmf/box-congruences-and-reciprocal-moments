module

public import BeyondBox.BilliardLaw.Gauge
public import BeyondBox.BilliardLaw.Profile

/-!
# A fixed positive set for every shifted tolerance
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

open MeasureTheory
open scoped ENNReal

def rich (B : ℕ → Finset ℕ) (ψ : ℕ → ℝ) : Set ℝ :=
  ⋂ L : ℕ, recurring (success B (tolerance ψ L))

theorem measurable_rich (B : ℕ → Finset ℕ) (ψ : ℕ → ℝ) :
    MeasurableSet (rich B ψ) :=
  MeasurableSet.iInter fun _ => measurable_recurring (fun _ => measurable_event _ _ _)

theorem rich_positive (hF : FordUpper) (hT : Tables)
    {ψ : ℕ → ℝ} (hψ : Gauge ψ) (hdiv : ¬ Summable (dyadicTerm ψ)) :
    ∃ B : ℕ → Finset ℕ, (∀ᶠ i in atTop, ∀ n ∈ B i, Balanced i n) ∧
      rich B ψ ⊆ Set.Icc (1/2) 2 ∧ 0 < volume (rich B ψ) := by
  obtain ⟨B,d,hd,hB,h⟩ := uniform_recurring hF hT
  let E := fun L => recurring (success B (tolerance ψ L))
  have hm (L : ℕ) : MeasurableSet (E L) := measurable_recurring fun _ => measurable_event _ _ _
  have hs (L : ℕ) : E L ⊆ Set.Icc (1/2) 2 :=
    recurring_subset (hB.mono fun i hi => event_subset hi ((hψ.tolerances L).bound i))
  have ha : Antitone E := by
    intro L M hLM
    refine recurring_mono (Eventually.of_forall fun i x hx => ?_)
    obtain ⟨p,hp,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨p,hp,mem_window.mpr
      ((mem_window.mp hx).trans (div_le_div_of_nonneg_right (hψ.nested hLM i) (sq_nonneg _)))⟩
  refine ⟨B,hB,(Set.iInter_subset E 0).trans (hs 0), hd.trans_le ?_⟩
  exact descending_lower hm ha (by finiteness : volume (Set.Icc (1/2 : ℝ) 2) ≠ ⊤)
    (Eventually.of_forall hs) (fun i => h _ (hψ.tolerances i) (hψ.mass_diverges hdiv i))

theorem rich_success {B : ℕ → Finset ℕ} {ψ : ℕ → ℝ} {α : ℝ}
    (hB : ∀ᶠ i in atTop, ∀ n ∈ B i, Balanced i n) (h : α ∈ rich B ψ) (L : ℕ) :
    ∃ᶠ i in atTop, ∃ p : ℕ × ℕ, Reduced i p ∧ α ∈ window i (tolerance ψ L i) p := by
  have ht := mem_recurring.mp (Set.mem_iInter.mp h L)
  refine (ht.and_eventually hB).mono ?_
  intro i hi
  obtain ⟨p,hp,hp'⟩ := Set.mem_iUnion₂.mp hi.1
  exact ⟨p,reduced_of_pair hi.2 hp,hp'⟩

end BeyondBox.BilliardLaw
