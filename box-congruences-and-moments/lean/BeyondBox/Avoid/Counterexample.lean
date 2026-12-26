module

public import BeyondBox.Avoid.Convergents

/-!
# Failure of the all-orders correlation prediction of Rudnick, Sarnak and Zaharescu
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc
open scoped Topology ContDiff ENNReal

namespace Correlation

variable {k d p q n m i j u v w L N : ℕ} {α x y z R A B C D t ε : ℝ} {a : ℤ}

open Grids
namespace Cantor

variable {b M P r : ℕ} {U V X Y Z Δ : ℝ}

open MeasureTheory

/-- The two arithmetic hypotheses and their stronger pointwise form. -/
def coefficients (d : ℕ) :=
  {α : ℝ | α ∈ Set.Ioo (0:ℝ) 1 ∧ Regular α ∧ recurs d α}

theorem Family.members (F : Family) :
    ∀ᵐ x ∂volume, x ∈ unit → F.value x ∈ coefficients F.d := by
  filter_upwards [F.regular] with x h hx
  have ht := h hx
  have hi := ht.irrational
  have hb := F.bounded hx
  exact ⟨⟨hb.1.lt_of_ne hi.ne_zero.symm,hb.2.lt_of_ne hi.ne_one⟩,ht,F.recurrence hx⟩

theorem exists_address {P : ℝ → Prop} (h : ∀ᵐ x ∂volume, x ∈ unit → P x) :
    ∃ x ∈ unit, P x := by
  by_contra! ht
  have hv : volume unit = 0 :=
    measure_mono_null (s:=unit) (t:={x|¬(x ∈ unit → P x)}) (fun x hx hp => ht x hx (hp hx)) (ae_iff.mp h)
  simp [unit,Real.volume_Ico] at hv

theorem exists_coefficient (hd : 2 ≤ d) : (coefficients d).Nonempty := by
  let F : Family := ⟨d,hd⟩
  obtain ⟨x,_,hx⟩ := exists_address F.members
  exact ⟨F.value x,hx⟩

/-- Counterexample for the correlation definition (1.5), page 38 of
Rudnick–Sarnak–Zaharescu (2001). The smooth symmetric test and its integral are
defined in Correlation/Test and Correlation/Poisson. No pair-law input is needed. -/
theorem rsz :
    ∃ α ∈ Set.Ioo (0:ℝ) 1, Irrational α ∧ Limit.Diophantine α ∧ full_core α ∧
      Regular α ∧ excess 2 3 α ∧
      (¬ Tendsto (fun N => statistic 2 4 N α) atTop (𝓝 (poisson 3))) ∧
      ∀ k : ℕ, 5 ≤ k → unbounded 2 k α := by
  obtain ⟨α,hα,hr,h⟩ := exists_coefficient (le_refl 2)
  exact ⟨α,hα,hr.irrational,hr.type,hr.convergents,hr,h.fourth,
    h.fourth.failure,fun _ => h.higher⟩

theorem pair_and_fourth (mt : PrimeBins.Mertens) (a : Tail.Mean)
    (h : α ∈ coefficients 2) :
    (∀ s : ℝ, 0 ≤ s → Tendsto (Limit.statistic α s) atTop (𝓝 s)) ∧
      excess 2 3 α :=
  ⟨fun _ => Limit.conjecture_one mt a h.2.1.type,h.2.2.fourth⟩

theorem higher_powers (h : α ∈ coefficients d) :
    (d = 3 → excess 3 2 α) ∧ (4 ≤ d → unbounded d 3 α) := by
  refine ⟨?_,fun hu => h.2.2.third hu⟩
  rintro rfl
  exact h.2.2.cubic

end Cantor

end Correlation

end BeyondBox.Pairs
