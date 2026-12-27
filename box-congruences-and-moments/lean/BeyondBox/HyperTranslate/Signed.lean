module

public import BeyondBox.HyperTranslate.Discarded

/-!
# Reduction of the one-coordinate problem to the critical signed blocks
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open HyperCompletion

def lostPairs (L : ℕ → ℝ) (q U H K : ℕ) (η : ℝ) :=
  (3+tauMax q) * (rowLoss L q * 2 * (mass q U H + mass q U H^2/K)) / gapScale q η

def highCost (L : ℕ → ℝ) (q U H K : ℕ) (η : ℝ) :=
  rowLoss L q * (4*q / ((q:ℝ)^(13/31+η)*H)) * (mass q U H + mass q U H^2/K)

def lowCost (L : ℕ → ℝ) (q U H K : ℕ) (η : ℝ) :=
  4 * (q:ℝ)^(7/31-η) * (9 * smallLoss L q * (mass q U H/K))^2

def blockCap (L : ℕ → ℝ) (q U H K : ℕ) (η B : ℝ) :=
  B + lostPairs L q U H K η + highCost L q U H K η + lowCost L q U H K η

variable {q x U H K g : ℕ} {a : ℤ} {η B : ℝ} {L : ℕ → ℝ}

theorem blockCap_nonneg (hl : Subpower L) (hq : 0 < q) (hb : 0 ≤ B) :
    0 ≤ blockCap L q U H K η B := by
  have ht := subpower_tauMax.pos hq
  have hr := (rowLoss_subpower hl).pos hq
  have hm := mass_nonneg q U H
  unfold blockCap lostPairs highCost lowCost gapScale
  positivity

theorem critical_partition (hl : Subpower L) (h : BoxBound L)
    (hs : SignedBound a q x U H K η B) (hb : 0 ≤ B)
    (hk : 2*(gapScale q η)^2 ≤ K) (hg : g ∣ q)
    [NeZero (q/g)] (d : GroupData a q (q/g) U H K g)
    {i : ℕ} (hi : i ∈ levels (q/g)) :
    rowBlock a x U H K g (q/g) (2^i) ≤ blockCap L q U H K η B := by
  have hq := d.lower.le.trans d.le
  have ht := subpower_tauMax.pos hq
  have hr := (rowLoss_subpower hl).pos hq
  have hm := mass_nonneg q U H
  have hd : 0 < gapScale q η := by unfold gapScale; positivity
  have lp : 0 ≤ lostPairs L q U H K η := by unfold lostPairs; positivity
  have hp : 0 ≤ highCost L q U H K η := by unfold highCost; positivity
  have sp : 0 ≤ lowCost L q U H K η := by unfold lowCost; positivity
  have hx : 0 < (2:ℕ)^i := by positivity
  unfold blockCap
  rcases le_or_gt (g:ℝ) (gapScale q η) with hsmall|hlarge
  · rcases lt_or_ge ((q:ℝ)^(7/31-η)) (Nat.cast ((2:ℕ)^i) : ℝ) with hm₁|hm₁
    · rcases lt_or_ge (Nat.cast ((2:ℕ)^i) : ℝ) ((q:ℝ)^(13/31+η)/g) with hm₂|hm₂
      · have hc := hs g hg d.group_le i hi ⟨hsmall,hm₁,hm₂⟩
        have hrm := restricted_removed hl h d hx hsmall hk x
        have he := restricted_split a x U H K g (q/g) (2^i) (gapScale q η)
        have hh := (congrArg norm he).le.trans ((norm_add_le _ _).trans (add_le_add hc hrm))
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rowBlock_nonneg _ _ _ _ _ _ _ _)] at hh
        exact hh.trans (by unfold lostPairs; linarith only [hp,sp])
      · refine (large_frequency (B:=(q:ℝ)^(13/31+η)) hl h d hx (by positivity) hm₂ x).trans ?_
        change highCost L q U H K η ≤ _
        linarith only [hb,lp,sp]
    · refine (small_frequency hl h d hm₁ x).trans ?_
      change lowCost L q U H K η ≤ _
      linarith only [hb,lp,hp]
  · refine (large_divisor hl h d hx hlarge hd x).trans ?_
    change lostPairs L q U H K η ≤ _
    linarith only [hb,sp,hp]

def rowCap (L : ℕ → ℝ) (q U H K : ℕ) (η B : ℝ) :=
  2*(q.divisors.card:ℝ)^2*(envelope budget q * blockCap L q U H K η B +
    (mass q U H/K + (H:ℝ)/q)^2)

/-- All blocks outside the unresolved range are included on the right,
with their own frequency or degree saving. -/
theorem row_signed (hl : Subpower L) (h : BoxBound L)
    (hs : SignedBound a q x U H K η B) (hb : 0 ≤ B)
    (hd : 2*(gapScale q η)^2 ≤ K) (ha : IsCoprime a (q:ℤ))
    (hk : 0 < K) (hkq : K < q) (hu : K ≤ U) (hU : U ≤ q) (hh : 0 < H) :
    row a q U H K x / q ≤ rowCap L q U H K η B := by
  have hq := hk.trans hkq
  have : NeZero q := ⟨hq.ne'⟩
  refine row_from_blocks ha hk hkq hu hU hh (blockCap_nonneg hl hq hb) ?_
  intro g hg _ i hi
  exact critical_partition hl h hs hb hd (Nat.dvd_of_mem_divisors (mem_filter.mp hg).1)
    (group_data ha hkq hu hU hh hg) hi

end BeyondBox.HyperTranslate
