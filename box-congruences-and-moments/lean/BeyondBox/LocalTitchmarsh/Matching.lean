module

public import BeyondBox.LocalTitchmarsh.Readout
public import BeyondBox.LocalTitchmarsh.Labelled
public import BeyondBox.LocalTitchmarsh.Failure
public import BeyondBox.LocalTitchmarsh.Exceptions
public import BeyondBox.LocalTitchmarsh.Coupled

/-!
# Assembly of the labelled comparison from analytic and sieve inputs
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.MarkedComparison

variable {ι κ κ' γ γ' β β' τ τ' : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Fintype κ'] [Fintype β] [Fintype β']
    {Q : ℕ} {s : ℤ} {I : ι → Segment} {U : Finset ℕ} {B z : ℝ}
    {S T : Search (Option ι)}
    {A : Atlas S (ambient Q I) κ γ β τ} {R : Atlas T (ambient Q I) κ' γ' β' τ'}

/-- The common, partition-independent portion of the comparison. -/
structure Common (Q : ℕ) (I : ι → Segment) (s : ℤ) (U : Finset ℕ) (B z : ℝ) where
  size : 0 < realVolume I
  rate : 0 ≤ B
  margin : 0 ≤ z
  small : z ≤ 1
  flag : (Option ι → ℕ) → Prop
  D : Finset (State Q I)
  subset : D ⊆ flagged Q I flag
  weight : WeightInput Q I s z
  powers : weight.powerCost ≤ Q * realVolume I * B * z
  sieve : Exceptional D weight
  secondary : sieve.cost ≤ Q * realVolume I * B * z
  C : ℕ → ℝ
  nonnegative : ∀ q, 0 ≤ C q
  lists : ∀ q ∈ Ico Q (2*Q), q.Coprime s.natAbs →
    ∃ t : Pattern q s I U flag B, t.cost ≤ C q
  cost : ∑ q ∈ Ico Q (2*Q), C q ≤ Q * realVolume I * B * z

/-- The chart data refer separately to primary and reserve cells. Their costs are
computed from the marked estimates, including the repeated-prime correction. -/
structure Searches (d : Common Q I s U B z)
    (A : Atlas S (ambient Q I) κ γ β τ) (R : Atlas T (ambient Q I) κ' γ' β' τ') where
  first : ∀ t : State Q I, t ∈ flagged Q I d.flag ↔ ¬A.success t.val
  second : ∀ t : State Q I, t ∈ flagged Q I d.flag \ d.D ↔ R.success t.val
  primary : Analytic A s
  reserve : Analytic R s
  primary_cost : primary.cost ≤ Q * realVolume I * B * z
  reserve_cost : reserve.cost ≤ Q * realVolume I * B * z

variable {d : Common Q I s U B z}

set_option maxHeartbeats 700000 in
theorem Searches.budget (r : Searches d A R) :
    Budget (Fintype.card ι) s.natAbs Q (realVolume I) B z (μ s) (ν s)
      (flagged Q I d.flag) d.D (kernel A) (kernel R) := by
  obtain ⟨v, hv, ho, ht⟩ := d.weight.overlap (flagged Q I d.flag)
  refine ⟨d.weight.hQ, d.size, d.rate, d.margin, d.small, μ_nonneg s,
    ν_nonneg d.weight.hQ d.weight.hs, d.subset,
    kernel_success r.first, ?_,
    (r.primary.bound d.weight.hQ).trans r.primary_cost,
    (r.reserve.bound d.weight.hQ).trans r.reserve_cost,
    d.sieve.mass.trans d.secondary, (failure_mass d.nonnegative d.lists).trans d.cost,
    v, hv, ho, ht.trans d.powers⟩
  intro x
  rw [kernel_reserve r.second x]
  simp only [mem_sdiff]

/-- The three-cell refinement is permitted to depend on the chosen family of boxes.
All labels are read through the same kernel for that family. -/
def assemble (d : Common Q I s U B z)
    (A : (ℕ → Subboxes I) → Atlas S (ambient Q I) κ γ β τ)
    (R : Atlas T (ambient Q I) κ' γ' β' τ')
    (r : ∀ g, Searches d (A g) R)
    (ha : ∀ g, (A g).faithful)
    (hf : ∀ g u, u ∈ (A g).index → S.coord ((A g).tag u).1 ≠ none)
    (hr : ∀ g, (A g).refines none (targetCells g))
    (hp : ∀ g p, p ∈ U → Nat.Prime p ∧ p ≤ (r g).primary.w₀)
    (hc : Reference Q I s U (realVolume I * B)) : Input β β' Q I s U B z where
  F := flagged Q I d.flag
  D := d.D
  K g := kernel (A g)
  J _ := kernel R
  estimates g := (r g).budget
  read g := atlas_decoder g d.weight.hQ (ha g) (hf g) (hr g) (r g).primary.above (hp g)
  model := hc

end BeyondBox.LocalTitchmarsh

end

/-!
# Normalized variation and a coupling respecting the arithmetic record
-/

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.MarkedComparison ArithmeticFunction

variable {ι κ κ' γ γ' β β' τ τ' : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Fintype κ'] [Fintype β] [Fintype β']
    {Q : ℕ} {s : ℤ} {I : ι → Segment} {U : Finset ℕ} {B z : ℝ}
    {S T : Search (Option ι)}
    {A : Atlas S (ambient Q I) κ γ β τ} {R : Atlas T (ambient Q I) κ' γ' β' τ'}
    {d : Common Q I s U B z}

def variationError (k s : ℕ) (B z : ℝ) :=
  (18 + 2 * blockConstant k s) * blockConstant k s * B * z

theorem Searches.normalized (r : Searches d A R)
    (hex : ∃ q ∈ Ico Q (2*Q), q.Coprime s.natAbs) (hb : B ≤ 1)
    (hz : 8 * blockConstant (Fintype.card ι) s.natAbs * z ≤ 1)
    (hc : Reference Q I s U (realVolume I * z)) :
    0 < (∑ t : State Q I, μ s t) ∧ 0 < (∑ t : State Q I, ν s t) ∧
    |lawTV (fullRecord (kernel A) (flagged Q I d.flag)) (μ s) (ν s) - B| ≤
      variationError (Fintype.card ι) s.natAbs B z :=
  r.budget.probability d.weight.hs hex hb hz (hc.total.trans_eq (mul_assoc _ _ _).symm)

/-- The matched relation includes the same marked bands and residual tuple.
The following properties spell out the consequences for the modulus, signs and ratios. -/
def stayed (A : Atlas S (ambient Q I) κ γ β τ) (ε : ℝ) (x y : State Q I) : Prop :=
  A.matched x.val y.val ∧ x.val none = y.val none ∧
    (∀ i, liouville (x.val (some i)) = liouville (y.val (some i))) ∧
    (∀ i, |(x.val (some i) : ℝ) / y.val (some i) - 1| ≤ ε)

theorem Searches.coupling (r : Searches d A R)
    (hex : ∃ q ∈ Ico Q (2*Q), q.Coprime s.natAbs) (hb : B ≤ 1)
    (hz : 8 * blockConstant (Fintype.card ι) s.natAbs * z ≤ 1)
    (hc : Reference Q I s U (realVolume I * z))
    (ha : A.faithful) (hf : ∀ u ∈ A.index, S.coord (A.tag u).1 ≠ none)
    {ε : ℝ} (he : 0 ≤ ε) (hn : A.narrow ε) :
    ∃ P : State Q I → State Q I → ℝ, Couples (μ s) (ν s) P ∧
      ∑ x, ∑ y, (if stayed A ε x y then 0 else P x y) ≤
        B + variationError (Fintype.card ι) s.natAbs B z := by
  have h (x y : State Q I) (hm : A.matched x.val y.val) : stayed A ε x y :=
    ⟨hm, A.same_coordinate hm (fun u hu => (hf u hu).symm),
      fun i => A.sign_retained hm (some i), fun i =>
        A.matched_ratio hm he hn (some i) (positive_entry d.weight.hQ y.prop _)⟩
  exact r.budget.coupled d.weight.hs hex hb hz (hc.total.trans_eq (mul_assoc _ _ _).symm)
    (stayed A ε) (fun x => h x x (Or.inl rfl))
    fun x y _ hx hy => h x y (A.match_success ha x.prop y.prop hx hy)

end BeyondBox.LocalTitchmarsh
