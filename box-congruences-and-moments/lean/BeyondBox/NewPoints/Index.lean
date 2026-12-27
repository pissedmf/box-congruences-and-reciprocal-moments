module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Permutation indices and the two exponents
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm
open scoped Classical

namespace BeyondBox.NewPoints

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- Number of letters less the number of cycles, including fixed letters.
The multiset used by `cycleType` omits the fixed letters from both counts. -/
def permIndex (σ : Perm Ω) : ℕ := σ.cycleType.sum - σ.cycleType.card

theorem permIndex_formula (σ : Perm Ω) :
    permIndex σ = Fintype.card Ω -
      (σ.cycleType.card + (Fintype.card Ω - σ.cycleType.sum)) := by
  unfold permIndex
  have := σ.sum_cycleType_le
  omega

private theorem twice_card_le_sum (S : Multiset ℕ) (h : ∀ n ∈ S, 2 ≤ n) :
    2 * S.card ≤ S.sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons a S ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hs := ih fun n hn => h n (Multiset.mem_cons_of_mem hn)
    rw [Multiset.card_cons, Multiset.sum_cons]
    omega

theorem card_le_permIndex (σ : Perm Ω) : σ.cycleType.card ≤ permIndex σ := by
  have := twice_card_le_sum σ.cycleType (fun _ => two_le_of_mem_cycleType)
  unfold permIndex
  omega

theorem permIndex_pos {σ : Perm Ω} (hσ : σ ≠ 1) : 0 < permIndex σ :=
  (card_cycleType_pos.mpr hσ).trans_le (card_le_permIndex σ)

theorem swap_of_permIndex_one {σ : Perm Ω} (hσ : permIndex σ = 1) :
    σ.IsSwap := by
  have h : σ.cycleType.card = 1 := by
    have hle := card_le_permIndex σ
    have hc : σ ≠ 1 := by
      intro e
      simp [e, permIndex] at hσ
    have := card_cycleType_pos.mpr hc
    omega
  obtain ⟨n, hn⟩ := Multiset.card_eq_one.mp h
  rw [isSwap_iff_cycleType, hn]
  simp [permIndex, hn] at hσ
  have hn' : n = 2 := by omega
  rw [hn']

/-- Uniform cost per index for a permutation. The only extremal case is
a transposition, since the numerator is strictly less than one. -/
theorem perm_cost_le (σ : Perm Ω) :
    1 - 1 / (orderOf σ : ℝ) ≤ 1/2 * (permIndex σ : ℝ) := by
  by_cases he : σ = 1
  · simp [he, permIndex]
  by_cases h : permIndex σ = 1
  · rw [(swap_of_permIndex_one h).orderOf, h]
    norm_num
  have h2 : 2 ≤ permIndex σ := by have := permIndex_pos he; omega
  have hi : 2 ≤ (permIndex σ : ℝ) := by exact_mod_cast h2
  have hd : 0 ≤ 1 / (orderOf σ : ℝ) := by positivity
  linarith

variable {G : Type} [Group G] [Fintype G] [Nontrivial G]

/-- The finite set in both extrema. -/
def active (G : Type) [Group G] [Fintype G] := (univ : Finset G).erase 1

omit [Nontrivial G] in
@[simp] theorem mem_active (τ : G) : τ ∈ active G ↔ τ ≠ 1 := by simp [active]

theorem active_nonempty (G : Type) [Group G] [Fintype G] [Nontrivial G] :
    (active G).Nonempty := by
  obtain ⟨τ, hτ⟩ := exists_ne (1 : G)
  exact ⟨τ, (mem_active _).mpr hτ⟩

def costRatio (ind : G → ℕ) (τ : G) : ℝ :=
  (1 - 1 / (orderOf τ : ℝ)) / ind τ

def b (ind : G → ℕ) : ℝ :=
  ((active G).image (costRatio ind)).max' ((active_nonempty G).image _)

def a (ind : G → ℕ) : ℝ :=
  1 / (((active G).image ind).min' ((active_nonempty G).image _) : ℝ)

theorem b_attained (ind : G → ℕ) : ∃ τ : G, τ ≠ 1 ∧ costRatio ind τ = b ind := by
  obtain ⟨τ, hτ, he⟩ := mem_image.mp (max'_mem ((active G).image (costRatio ind))
    ((active_nonempty G).image _))
  exact ⟨τ, (mem_active _).mp hτ, he⟩

theorem le_b (ind : G → ℕ) {τ : G} (hτ : τ ≠ 1) : costRatio ind τ ≤ b ind :=
  le_max' _ _ (mem_image_of_mem _ ((mem_active _).mpr hτ))

variable {ind : G → ℕ}

theorem b_nonneg (ind : G → ℕ) : 0 ≤ b ind := by
  obtain ⟨τ, _, he⟩ := b_attained ind
  rw [← he, costRatio]
  have h1 : 1 ≤ (orderOf τ : ℝ) := by exact_mod_cast (show 1 ≤ orderOf τ from orderOf_pos τ)
  exact div_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le one_pos h1 |>.trans (by simp)))
    (by positivity)

theorem b_cost (hi : ∀ τ : G, τ ≠ 1 → 0 < ind τ) (τ : G) :
    1 - 1 / (orderOf τ : ℝ) ≤ b ind * ind τ := by
  by_cases h : τ = 1
  · rw [h, orderOf_one, Nat.cast_one, div_one, sub_self]
    exact mul_nonneg (b_nonneg _) (by positivity)
  exact (div_le_iff₀ (by exact_mod_cast hi τ h : (0 : ℝ) < ind τ)).mp (le_b ind h)

theorem b_lt_a (hi : ∀ τ : G, τ ≠ 1 → 0 < ind τ) : b ind < a ind := by
  obtain ⟨τ, hτ, he⟩ := b_attained ind
  let m := ((active G).image ind).min' ((active_nonempty G).image _)
  have hm : m ≤ ind τ := min'_le _ _ (mem_image_of_mem _ ((mem_active _).mpr hτ))
  have hmem : m ∈ (active G).image ind := min'_mem _ _
  obtain ⟨σ, hσ, he'⟩ := mem_image.mp hmem
  have hmpos : 0 < m := (hi σ ((mem_active _).mp hσ)).trans_eq he'
  rw [← he, costRatio]
  have ho : 0 < (orderOf τ : ℝ) := by exact_mod_cast orderOf_pos τ
  exact lt_of_lt_of_le
    (div_lt_div_of_pos_right (sub_lt_self _ (one_div_pos.mpr ho))
      (by exact_mod_cast hi τ hτ : (0 : ℝ) < ind τ))
    (one_div_le_one_div_of_le (by exact_mod_cast hmpos : (0 : ℝ) < m) (by exact_mod_cast hm))

end BeyondBox.NewPoints
