module

public import BeyondBox.LocalAssembly.Growth
public import BeyondBox.TupleBudgets.Double

/-!
# Uniform outer boxes and their primary and reserve ranges
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly


open BeyondBox.LocalTitchmarsh BeyondBox.SiftTuples BeyondBox.MarkedComparison
open BeyondBox.MarkedThreshold Real Filter

variable {ι : Type*} [Fintype ι] {Q X : ℕ} {I : ι → Segment} {M α : ι → ℝ}
  {D L η ρ : ℝ} {s : ℤ}

structure Setup (Q X : ℕ) (I : ι → Segment) (M α : ι → ℝ) (s : ℤ) (D L ρ η : ℝ) : Prop where
  h : Sizes Q M α I D
  hl : log (scale Q M) = L
  e : Envelope (Fintype.card ι) s L X
  wide : Wide Q M I
  rho : 0 ≤ ρ
  pos : 0 < η
  small : η < 1/16
  gaps : ∀ i, ρ + 8 * η ≤ α i
  size : 5 * log 2 ≤ η * log L

theorem setup_eventually (α : ι → ℝ) (D : ℝ) (hs : 0 < s.natAbs) (hρ : 0 ≤ ρ)
    (hη : 0 < η) (hη' : η < 1/16) (ha : ∀ i, ρ + 8 * η ≤ α i) :
    ∀ᶠ L : ℝ in atTop, ∃ X, ∀ {Q : ℕ} {I : ι → Segment} {M : ι → ℝ},
      Sizes Q M α I D → log (scale Q M) = L → Setup Q X I M α s D L ρ η := by
  filter_upwards [envelope_eventually (Fintype.card ι) hs,
    wide_eventually α D hη (fun i => by linarith [ha i]),
    tendsto_log_atTop.eventually_ge_atTop (5 * log 2 / η)] with L he hw ht
  obtain ⟨X, hX⟩ := he
  refine ⟨X, fun {_ _ _} h hl => ⟨h, hl, hX, hw h hl, hρ, hη, hη', ha, ?_⟩⟩
  linarith [(div_le_iff₀ hη).mp ht]

section
local instance : DecidableEq ℕ := fun a b => Classical.propDecidable (a = b)

theorem mem_index {κ : Type*} [Fintype κ] {A : κ → Finset ℕ} {j : ℕ}
    (hj : j ∈ indexedUnion A) : ∃ r ∈ (univ : Finset κ), j ∈ A r :=
  mem_biUnion.mp hj

end

namespace Setup

variable (z : Setup Q X I M α s D L ρ η)
include z

theorem one : 1 ≤ L := z.e.large

theorem positive : 0 < L := zero_lt_one.trans_le z.one

theorem bound (i : ι) : α i ≤ 1/2 := (z.h.exponent i).2

theorem low (u : Slot ι) : L^(ρ+η) ≤ (layout X L ρ η α).lower u := by
  rcases u with ⟨b,i,r⟩
  cases b with
  | false => exact le_rfl
  | true =>
    exact rpow_le_rpow_of_exponent_le z.one (show ρ+η ≤ α i - 2*η by linarith [z.gaps i,z.pos])

theorem high (u : Slot ι) : (layout X L ρ η α).upper u ≤ log X :=
  (band_limit z.one z.pos z.bound u).trans z.e.logLower

theorem cap (u : Slot ι) : (layout X L ρ η α).upper u ≤ (2:ℝ)^divisions L :=
  (band_limit z.one z.pos z.bound u).trans (covered z.positive)

theorem card (i : ι) (r : Fin 4) :
    (primary (layout X L ρ η α) i r).card = bandSizes L ρ η (α i) r := by
  refine TupleBudgets.slot_card _ (s := (false,i,r)) (a := ρ+η) (b := α i-2*η) z.positive
    rfl rfl (z.cap _) ?_ ?_
  · rw [le_div_iff₀ log_two_pos]
    linarith [z.size, log_two_pos, mul_nonneg z.rho (log_nonneg z.one)]
  · rw [le_div_iff₀ log_two_pos, add_mul, div_mul_cancel₀ _ log_two_pos.ne']
    linarith [z.size, log_two_pos, mul_le_mul_of_nonneg_right (z.gaps i) (log_nonneg z.one)]

theorem fair (K : ℕ) :
    fairShare (primary (layout X L ρ η α)) K = primaryRate K α ρ η L := by
  simp only [fairShare, z.card]
  rfl

omit [Fintype ι] z in
theorem primary_ranges (i : ι) (j : ℕ)
    (hj : j ∈ indexedUnion (primary (layout X L ρ η α) i)) :
    L^(ρ+η) ≤ (2:ℝ)^j ∧ (2:ℝ)^(j+1) ≤ L^(α i-2*η) := by
  obtain ⟨r, _, hr⟩ := mem_index hj
  exact (mem_filter.mp hr).2.2

theorem span (i : ι) (j : ℕ)
    (hj : j ∈ indexedUnion (lists (layout X L ρ η α) (some i))) :
    L^η ≤ (2:ℝ)^j ∧ (2:ℝ)^(j+1) ≤ L^(α i-η) := by
  obtain ⟨r, _, hr⟩ := mem_index hj
  cases r with
  | inl r =>
    have h := (mem_filter.mp (show j ∈ (layout X L ρ η α).indices (false,i,r) from hr)).2.2
    exact ⟨(lower_band z.one z.rho z.pos z.gaps _).trans h.1,
      h.2.trans (rpow_le_rpow_of_exponent_le z.one (show α i-2*η ≤ α i-η by linarith [z.pos]))⟩
  | inr r =>
    have h := (mem_filter.mp (show j ∈ (layout X L ρ η α).indices (true,i,r) from hr)).2.2
    exact ⟨(lower_band z.one z.rho z.pos z.gaps _).trans h.1, h.2⟩

theorem all_span (i : Option ι) (j : ℕ)
    (hj : j ∈ indexedUnion (lists (layout X L ρ η α) i)) :
    L^η ≤ (2:ℝ)^j ∧ (2:ℝ)^(j+1) ≤ L^((1:ℝ)/2) := by
  cases i with
  | none =>
    obtain ⟨r, _, hr⟩ := mem_index hj
    exact False.elim (notMem_empty _ hr)
  | some i =>
    obtain ⟨hl, hu⟩ := z.span i j hj
    exact ⟨hl, hu.trans (rpow_le_rpow_of_exponent_le z.one (by linarith [z.bound i,z.pos]))⟩

end Setup

end BeyondBox.LocalAssembly
