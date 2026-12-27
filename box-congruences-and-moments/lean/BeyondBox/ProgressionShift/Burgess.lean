module

public import BeyondBox.ProgressionShift.Average
public import BeyondBox.ProgressionShift.Combine
public import BeyondBox.ProgressionShift.Parameters

/-!
# Burgess amplification for proper progressions of fixed rank
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProgressionShift

open scoped Pointwise

/-- The proper progression power saving, uniform in the prime, digits,
generators, offset and character. -/
def Cancellation (ι : Type*) [Fintype ι] [DecidableEq ι] (δ : ℝ) : Prop :=
  ∃ ω C : ℝ, 0 < ω ∧ 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime]
    (χ : DirichletCharacter ℂ p), χ ≠ 1 →
    ∀ (h : Widths ι) (a : (ι → ℤ) →+ ZMod p) (b : ZMod p),
      Set.InjOn (fun x => a x + b) h.grid →
      let A := h.grid.image (fun x => a x + b)
      (p : ℝ)^(1/4 + δ) ≤ A.card →
        ‖∑ x ∈ A, χ x‖ ≤ C * A.card * (p : ℝ)^(-ω)

theorem burgess {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hE : ∀ ε : ℝ, 0 < ε → Energy (2 ^ Fintype.card ι * 4) ε)
    (hm : CompleteMoment) {δ : ℝ} (hδ : 0 < δ) : Cancellation ι δ := by
  let d := Fintype.card ι
  let r := 2 * d
  obtain ⟨θ,η,ω,k,hθ,ht,hη,hω,hk,hw,he,hz,hs⟩ := parameters r hδ
  obtain ⟨L,hL,hLe⟩ := hE η hη
  obtain ⟨C,hC,hCe⟩ := hm k hk
  let Y := ((k : ℝ) + 2)^r
  let F := 20 * L * Y^2
  let G := 1 + 2*C*F
  have hY : 0 < Y := by unfold Y; positivity
  have hF : 0 ≤ F := by unfold F; positivity
  have hG : 0 < G := by unfold G; positivity
  refine ⟨ω,G + Y + 2*d,hω,by positivity,?_⟩
  intro p hp χ hχ h a b hi A hN
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hn : (p : ℝ)^(1/4 + θ) ≤ A.card :=
    (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)).trans hN
  obtain ⟨U,hkU,hUω,hUk,hbl⟩ := length_choice (r := r) hp1 hη hw he
  have hU := hk.trans_le hkU
  let B := (small h U).grid.image a
  obtain ⟨ha,hb,hbN,S,hA,hB,hSN,hSS⟩ := container h a b hi hU
  have hB0 : (0:ℝ) < B.card := by exact_mod_cast hb.card_pos
  have hA0 : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
  have hbn : (A.card : ℝ) ≤ B.card * Y * (p : ℝ)^(η * r) :=
    hbl _ _ (by exact_mod_cast hbN) hB0.le
  have hz' := zero_cost hp1 hn hbn hz
  have hSp : (S.card : ℝ) ≤ p := by
    exact_mod_cast (card_le_univ S).trans_eq (ZMod.card p)
  have hEn := hLe p S (ha.mono hA) (by exact_mod_cast hSS)
  have hEc := energy_cost hp1 hn hbn (Nat.cast_nonneg S.card)
    (by exact_mod_cast hSN) hSp ht hL hEn hη hs
  have hU0 : (0:ℝ) < U := by positivity
  have hM : 0 < (B.card : ℝ) * A.card := mul_pos hB0 hA0
  have hCm := (hCe p χ hχ U hkU).trans (complete_cost hp0 hU0 hC hUk)
  have hV := remove_power hk hM hU0 (Real.rpow_pos_of_pos hp0 ω)
    (Nat.cast_nonneg (S.mulEnergy S)) hC hF (amplification χ U ha hb hA hB hk) hCm hEc
  exact assemble hp0 hA0.le hB0 hU0 (Nat.cast_nonneg d) hz' hUω
    (averaging χ h a b hi hU) hV

end BeyondBox.ProgressionShift
