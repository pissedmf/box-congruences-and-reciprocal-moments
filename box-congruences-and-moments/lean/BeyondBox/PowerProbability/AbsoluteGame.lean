module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# The absolute game on the line and full-radius deletion strategies
-/

@[expose] public section

noncomputable section

open Filter
open scoped Classical

namespace BeyondBox.PowerProbability

structure Turn where
  center : ℝ
  radius : ℝ

/-- The strategy sees the whole finite history of Bob's intervals.
Alice may always enlarge her deletion to the maximum allowed radius. -/
abbrev Strategy := (n : ℕ) → (Fin (n + 1) → Turn) → ℝ

def response (A : Strategy) (b : ℕ → Turn) (n : ℕ) : ℝ :=
  A n (fun i => b i.val)

/-- Nested closed intervals, with Bob's next interval disjoint from the
deletion of radius `β * (b n).radius`. -/
structure Legal (β : ℝ) (A : Strategy) (b : ℕ → Turn) : Prop where
  positive (n : ℕ) : 0 < (b n).radius
  lower (n : ℕ) : β * (b n).radius ≤ (b (n+1)).radius
  nested (n : ℕ) :
    |(b (n+1)).center - (b n).center| + (b (n+1)).radius ≤ (b n).radius
  disjoint (n : ℕ) :
    β * (b n).radius + (b (n+1)).radius < |(b (n+1)).center - response A b n|

def AbsoluteWinning (E : Set ℝ) : Prop :=
  ∀ β : ℝ, 0 < β → β < 1/3 → ∃ A : Strategy, ∀ b, Legal β A b →
    ∃ x ∈ E, ∀ n, |x - (b n).center| ≤ (b n).radius

theorem winning_mono {E F : Set ℝ} (h : E ⊆ F) (hE : AbsoluteWinning E) :
    AbsoluteWinning F := by
  intro β hβ hβ'
  obtain ⟨A, hA⟩ := hE β hβ hβ'
  refine ⟨A, fun b hb => ?_⟩
  obtain ⟨x, hx, hx'⟩ := hA b hb
  exact ⟨x, h hx, hx'⟩

variable {β : ℝ} {A : Strategy} {b : ℕ → Turn}

theorem Legal.point (hb : Legal β A b) : ∃ x, ∀ n, |x - (b n).center| ≤ (b n).radius := by
  let l := fun n => (b n).center - (b n).radius
  let u := fun n => (b n).center + (b n).radius
  have hl : Monotone l := monotone_nat_of_le_succ fun n => by
    unfold l
    linarith [(abs_le.mp (le_sub_iff_add_le.mpr (hb.nested n))).1]
  have hu : Antitone u := antitone_nat_of_succ_le fun n => by
    unfold u
    linarith [(abs_le.mp (le_sub_iff_add_le.mpr (hb.nested n))).2]
  have hlu (i j : ℕ) : l i ≤ u j := by
    refine (hl (le_max_left i j)).trans (le_trans ?_ (hu (le_max_right i j)))
    unfold l u
    linarith [hb.positive (max i j)]
  refine ⟨⨆ i, l i, fun n => ?_⟩
  have h₁ := le_ciSup (show BddAbove (Set.range l) from
    ⟨u 0, by rintro _ ⟨i, rfl⟩; exact hlu i 0⟩) n
  have h₂ := ciSup_le (fun i => hlu i n)
  exact abs_le.mpr ⟨by change (b n).center - (b n).radius ≤ _ at h₁; linarith,
    by change _ ≤ (b n).center + (b n).radius at h₂; linarith⟩

theorem Legal.avoids (hb : Legal β A b) {x : ℝ}
    (hx : ∀ n, |x - (b n).center| ≤ (b n).radius) (n : ℕ) :
    β * (b n).radius < |x - response A b n| := by
  have h := abs_sub_le (b (n+1)).center x (response A b n)
  rw [abs_sub_comm (b (n+1)).center x] at h
  linarith [hx (n+1), hb.disjoint n]

/-- Centering the deletion at most half a deletion radius beyond Bob's
interval guarantees uniform shrinkage, even when a forbidden center is outside. -/
theorem Legal.crosses (hb : Legal β A b) (hβ : 0 < β) (hβ' : β < 1/3)
    (ha : ∀ n, |(b n).center - response A b n| ≤ (1 + β/2) * (b n).radius)
    {T : ℝ} (hT : 0 < T) (hT' : T < (b 0).radius) :
    ∃ n, β * T < (b n).radius ∧ (b n).radius ≤ T := by
  have hstep (n : ℕ) : (b (n+1)).radius ≤ (1-β/4) * (b n).radius := by
    linarith [hb.nested n, hb.disjoint n, ha n,
      abs_sub_le (b (n+1)).center (b n).center (response A b n)]
  have hh : 0 ≤ 1 - β/4 := by linarith
  have hbound (n : ℕ) : (b n).radius ≤ (1-β/4)^n * (b 0).radius := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (hstep n).trans (mul_le_mul_of_nonneg_left ih hh)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hh (by linarith)).mul_const (b 0).radius
  rw [zero_mul] at ht
  have hex : ∃ n, (b n).radius ≤ T := by
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hT)).exists
    exact ⟨n, (hbound n).trans hn.le⟩
  have hs := Nat.find_spec hex
  refine ⟨Nat.find hex, ?_, hs⟩
  have hne : Nat.find hex ≠ 0 := by
    intro he
    rw [he] at hs
    exact hT'.not_ge hs
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hn : T < (b m).radius := lt_of_not_ge
    (Nat.find_min hex (show m < Nat.find hex by rw [hm]; exact Nat.lt_succ_self _))
  rw [hm]
  exact (mul_lt_mul_of_pos_left hn hβ).trans_le (hb.lower m)

end BeyondBox.PowerProbability
