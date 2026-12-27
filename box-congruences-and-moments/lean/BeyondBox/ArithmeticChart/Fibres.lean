module

public import BeyondBox.ArithmeticChart.Scalar

/-!
# Nonzero product fibres and multiplicative energy on sets of bounded doubling
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Geometry BeyondBox.Sparse BeyondBox.BaseCase
open scoped Classical

namespace BeyondBox.ArithmeticChart

open scoped Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D : ι → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {pairs : Datum → Prop} {C : ι → ℝ} {K ε : ℝ}

theorem canonical (hV : Truncated pairs)
    (hm : (single (rect_window ι)).Realizations pairs D (Fintype.card ι + 1))
    (hc : ∀ i, 0 ≤ C i) (h : ProgressionCover D (Singles ι) C K) (he : 0 < ε) :
    ∃ (k : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime] (S : ι → Finset (ZMod p)),
      (∀ i, (S i).Nonempty) → (∀ i, smallDoubling (S i) K) →
      MultiBound p (fun i => lifts (S i)) k (B * ((box S).card : ℝ)^ε) := by
  obtain ⟨k,B,hB,h'⟩ := multilinear hV hm hc h he
  refine ⟨k,B,hB,?_⟩
  intro p hp S hn hs
  have h₁ (i : ι) : (lifts (S i)).Nonempty := (hn i).image _
  have h₂ (i : ι) : smallDoubling (residueSet p (lifts (S i))) K := by
    rw [residue_lifts]; exact hs i
  have heq : (box fun i => lifts (S i)).card = (box S).card := by simp [card_box]
  have hh := h' p _ h₁ (fun i => lifts_inj (S i)) h₂
  rwa [heq] at hh

theorem product_estimate (hV : Truncated pairs)
    (hm : (single (rect_window ι)).Realizations pairs D (Fintype.card ι + 1))
    (hc : ∀ i, 0 ≤ C i) (h : ProgressionCover D (Singles ι) C K) (he : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime] (S : ι → Finset (ZMod p)),
      (∀ i, (S i).Nonempty) → (∀ i, smallDoubling (S i) K) →
      ∀ c : ZMod p, c ≠ 0 →
      ((BoxMoments.fibre (box S) (fun x => ∏ i, x i) c).card : ℝ) ≤
        B * ((box S).card : ℝ)^ε * max 1 ((box S).card / (p:ℝ)) := by
  obtain ⟨k,B,hB,h'⟩ := canonical hV hm hc h he
  exact ⟨B,hB,fun p _ S hn hs => product_fibre S (h' p S hn hs)⟩

theorem energy_estimate {D : Fin 2 → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {C : Fin 2 → ℝ} (hV : Truncated pairs)
    (hm : (single (rect_window (Fin 2))).Realizations pairs D (Fintype.card (Fin 2) + 1))
    (hc : ∀ i, 0 ≤ C i) (h : ProgressionCover D (Singles (Fin 2)) C K) (he : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)),
      S.Nonempty → smallDoubling S K →
      (S.mulEnergy S : ℝ) ≤
        (4 + B * ((S.card : ℝ)^2)^ε * max 1 ((S.card : ℝ)^2 / p)) * (S.card : ℝ)^2 ∧
      min ((S.card : ℝ)^2) p ≤ ((S * S).card : ℝ) * (4 + B * ((S.card : ℝ)^2)^ε) := by
  obtain ⟨k,B,hB,h'⟩ := canonical hV hm hc h he
  refine ⟨B,hB,?_⟩
  intro p hp S hn hs
  have h₁ := h' p (fun _ => S) (fun _ => hn) (fun _ => hs)
  have h₂ : (((box fun _ : Fin 2 => S).card : ℕ) : ℝ) = (S.card : ℝ)^2 := by simp [card_box]
  rw [h₂] at h₁
  have h₃ : 0 ≤ B * ((S.card : ℝ)^2)^ε := mul_nonneg (zero_le_one.trans hB) (by positivity)
  exact ⟨energy_bound h₃ h₁,product_set h₃ h₁⟩

end BeyondBox.ArithmeticChart
