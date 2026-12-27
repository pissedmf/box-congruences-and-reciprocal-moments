module

public import BeyondBox.SpecializationFields.Tuple
public import BeyondBox.SpecializationFields.Pairs

/-!
# Uniformity for all fibres of the good ramification support
-/

@[expose] public section

noncomputable section

open Finset Real BoxMoments.Geometry BeyondBox.BranchFactors
open scoped Classical

namespace BeyondBox.SpecializationFields

variable {τ ι : Type*} [Fintype ι] {m B s : ℕ} {b : BranchData ι m B}
    {A : Reduced τ} {D : τ → ℕ} {bad : Finset ℕ} {pairs : Datum → Prop}

private theorem bounded_coordinate (Q : Contacts A D bad b) {c : ℝ}
    (hs : 0 < s) (hg : A.r < s * c) (x : Fin s → τ) (R : Finset ℕ)
    (hr : ∀ i, ramified bad (D (x i)) = R) {E : ℝ}
    (he : c * (∑ i, log (A.h (x i))) ≤ mass R + E) :
    ∃ i, A.h (x i) ≤ exp ((log A.C + E) / (s * c - A.r)) := by
  have hR (i : Fin s) : mass R ≤ A.r * log (A.h (x i)) + log A.C := by
    simpa only [hr i] using Q.ramified_mass (x i)
  have hsum := sum_le_sum (s := univ) fun i _ => hR i
  by_contra! h
  have hu (i : Fin s) : log A.C + E < (s * c - A.r) * log (A.h (x i)) := by
    rw [mul_comm]
    exact (div_lt_iff₀ (sub_pos.mpr hg)).mp ((lt_log_iff_exp_lt (A.h_pos _)).mpr (h i))
  let : NeZero s := ⟨hs.ne'⟩
  have hl := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Fin s)).Nonempty)
    fun i _ => hu i
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum hl
  have hmul := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg s)
  linarith only [hmul, hsum, hl]

/-- Uniformly in the support R, all but a bounded-height set lie in
the Cartesian exceptional locus. No bound on D or on the height is assumed. -/
theorem uniform_ramification (Q : Contacts A D bad b) (hv : Truncated pairs)
    (models : ∀ s : ℕ, PowerModel pairs A bad s) :
    ∃ U : ℕ, ∀ (R : Finset ℕ) (S : Finset τ),
      (∀ t ∈ S, ramified bad (D t) = R) → S.card ≤ U := by
  let c : ℝ := ((B : ℝ) / m - 2) / 2
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr Q.pos
  have hc : 0 < c := by
    have hh : (2 : ℝ) < (B : ℝ) / m := (lt_div_iff₀ hm).mpr
      (by exact_mod_cast b.hyperbolic)
    unfold c
    linarith
  obtain ⟨s, hs⟩ := exists_nat_gt ((A.r : ℝ) / c)
  have hp : 0 < s := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hs)
  have hg := (div_lt_iff₀ hc).mp hs
  obtain ⟨f, E, hf, he⟩ := (models s).tuple_bound Q hv
  let H := exp ((log A.C + E) / (s * c - A.r))
  obtain ⟨N, hn⟩ := A.finite H
  refine ⟨N + (models s).chart.mult * width f, ?_⟩
  intro R S hR
  let L := S.filter (fun t => A.h t ≤ H)
  have hl : L.card ≤ N := hn L fun _ ht => (mem_filter.mp ht).2
  have hu : (S \ L).card ≤ (models s).chart.mult * width f := by
    by_contra! h
    obtain ⟨x, hx, hx'⟩ := (models s).chart.select hf h
    have hS := fun i => (mem_sdiff.mp (hx i)).1
    have hr := fun i => hR _ (hS i)
    obtain ⟨i, hi⟩ := bounded_coordinate Q hp hg x R hr (he x R hx' hr)
    exact (mem_sdiff.mp (hx i)).2 (mem_filter.mpr ⟨hS i, hi⟩)
  have hcard := card_sdiff_add_card_eq_card (show L ⊆ S from filter_subset _ _)
  omega

theorem uniform_fibres {κ : Type*} (f : τ → κ) (disc : κ → ℕ)
    (Q : Contacts A (disc ∘ f) bad b) (hv : Truncated pairs)
    (models : ∀ s : ℕ, PowerModel pairs A bad s) :
    ∃ U : ℕ, BoundedFibres f U := by
  obtain ⟨U, hu⟩ := uniform_ramification Q hv models
  refine ⟨U, fun k S hS => hu (ramified bad (disc k)) S ?_⟩
  intro t ht
  rw [Function.comp_apply, hS t ht]

end BeyondBox.SpecializationFields
