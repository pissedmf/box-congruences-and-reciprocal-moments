module

public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A finite tail bound for real powers
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DigitPath


theorem tail_sum (Q : ℕ) (hQ : 0 < Q) (δ : ℝ) (hδ : 0 < δ) (F : Finset ℕ)
    (h : ∀ q ∈ F, Q < q) :
    (∑ q ∈ F, (q:ℝ)^(-1-δ)) ≤ (Q:ℝ)^(-δ)/δ := by
  let M := Q + F.sup id
  let f (x : ℝ) := x^(-1-δ)
  let G := F.image (fun q => q-1)
  have hM : Q ≤ M := Nat.le_add_right _ _
  have hQ' : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hG : G ⊆ Ico Q M := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    have hh := h q hq
    have hu : q ≤ F.sup id := le_sup (f:=id) hq
    unfold M
    exact mem_Ico.mpr (by omega)
  have hi : Set.InjOn (fun q : ℕ => q-1) F := by
    intro a ha b hb he
    have h₁ := h a ha
    have h₂ := h b hb
    dsimp at he
    omega
  have he : (∑ q ∈ F, (q:ℝ)^(-1-δ)) = ∑ i ∈ G, f ↑(i+1) := by
    unfold G
    rw [sum_image hi]
    refine sum_congr rfl (fun q hq => ?_)
    rw [Nat.sub_add_cancel (show 1 ≤ q by have := h q hq; omega)]
  have hm : AntitoneOn f (Set.Icc Q M) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hQ'.trans_le hx.1) hxy (by linarith)
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg hG
    (fun i _ _ => show 0 ≤ f ↑(i+1) by unfold f; positivity)).trans
    ((hm.sum_le_integral_Ico hM).trans ?_)
  have hn : (0:ℝ) ∉ Set.uIcc (Q:ℝ) M := by
    rw [Set.uIcc_of_le (by exact_mod_cast hM)]
    exact fun hx => hQ'.not_ge hx.1
  unfold f
  rw [integral_rpow (Or.inr ⟨by linarith,hn⟩),show -1-δ+1 = -δ by ring,
    div_neg,← neg_div,neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hδ.le

end BeyondBox.DigitPath
