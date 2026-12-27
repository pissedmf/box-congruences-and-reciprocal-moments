module

public import BeyondBox.LocalTitchmarsh.Reference
public import BeyondBox.SiftTuples.Failure

/-!
# From the independent band model to the total failure mass
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.SiftTuples
open scoped Function

variable {ι : Type*} [Fintype ι] [Nonempty ι] {Q q : ℕ} {s : ℤ} {I : ι → Segment}
    {U : Finset ℕ} {B : ℝ} {flag : (Option ι → ℕ) → Prop}

def flagged (Q : ℕ) (I : ι → Segment) (flag : (Option ι → ℕ) → Prop) :=
  univ.filter fun t : State Q I => flag t.val

def listUnion {α : Type*} (L : Fin 4 → Finset α) := univ.biUnion L

/-- Lists, bands and geometric drifts on a fixed admissible modulus. -/
structure Pattern (q : ℕ) (s : ℤ) (I : ι → Segment) (U : Finset ℕ)
    (flag : (Option ι → ℕ) → Prop) (B : ℝ) where
  d : SieveInput q s I U
  band : ∀ i, ℕ → Finset ↥(d.P i \ d.W : Finset ℕ)
  lists : ι → Fin 4 → Finset ℕ
  K : ℕ
  e : ι → ℕ → ℝ
  disjoint : ∀ i, Pairwise (Disjoint on band i)
  distinct : ∀ i, Pairwise (Disjoint on lists i)
  drift : ∀ i, ∀ j ∈ listUnion (lists i), |2 * bandDensity (band i) j - 1| ≤ e i j
  small : ∑ i, (2 * ∑ j ∈ listUnion (lists i), e i j) ≤ 1/2
  rate : fairShare lists K = B
  event : ∀ x ∈ grid I, flag (place q x) ↔ fails d.covers d.C band lists K x

namespace Pattern

variable (t : Pattern q s I U flag B)

def cost : ℝ :=
  let S := series (Fintype.card ι) s.natAbs q
  let W := partialSeries (localKinds t.d.W q s) (cutoff t.d.w) (Fintype.card ι)
  t.d.localInput.basicCost + volume (lower I) (upper I) *
    (W * bandError t.lists t.e + |W - S|) * B +
    |volume (lower I) (upper I) - realVolume I| * |S| * |B|

theorem mass :
    |(∑ x ∈ grid I, if flag (place q x) then modelTuple s (place q x) else 0)
      - B * mainMass s q I| ≤ t.cost := by
  let S := series (Fintype.card ι) s.natAbs q
  let d := t.d.localInput
  have h := failure_model d.primes d.ordered d.positive d.coord d.covers
    (localKinds t.d.W q s) d.keep S (modelOnBox q s)
    d.nonneg d.weight d.truncation t.band t.lists t.K t.e t.disjoint t.distinct t.drift t.small
  rw [t.rate] at h
  have he : (grid I).filter (fun x => flag (place q x)) =
      (box (lower I) (upper I)).filter (fails t.d.covers t.d.C t.band t.lists t.K) :=
    filter_congr t.event
  rw [← sum_filter, he]
  refine (abs_sub_le _ (volume (lower I) (upper I) * S * B) _).trans (add_le_add h ?_)
  rw [mul_comm B, mainMass, ← sub_mul, ← sub_mul, abs_mul, abs_mul]

end Pattern

/-- The costs can be summed with their actual dependence on q. Inadmissible
moduli contribute exactly zero to both sides. -/
theorem failure_mass {C : ℕ → ℝ} (hC : ∀ q, 0 ≤ C q)
    (h : ∀ q ∈ Ico Q (2*Q), q.Coprime s.natAbs →
      ∃ t : Pattern q s I U flag B, t.cost ≤ C q) :
    |(∑ t ∈ flagged Q I flag, ν s t) -
      B * (realVolume I * sigmaQ (Fintype.card ι) s.natAbs Q)| ≤
      ∑ q ∈ Ico Q (2*Q), C q := by
  have he : (∑ t ∈ flagged Q I flag, ν s t) =
      ∑ q ∈ Ico Q (2*Q), ∑ x ∈ grid I,
        if flag (place q x) then modelTuple s (place q x) else 0 := by
    rw [flagged, sum_filter]
    exact ambient_sum I (fun x => if flag x then modelTuple s x else 0)
  rw [he, sigmaQ, mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
  by_cases hc : q.Coprime s.natAbs
  · obtain ⟨t, ht⟩ := h q hq hc
    exact t.mass.trans ht
  · have hz (x : ι → ℕ) : modelTuple s (place q x) = 0 := model_inadmissible hc x
    simpa only [series, ite_eq_right hc, mul_zero, hz, ite_self, sum_const_zero,
      sub_zero, abs_zero] using hC q

end BeyondBox.LocalTitchmarsh
