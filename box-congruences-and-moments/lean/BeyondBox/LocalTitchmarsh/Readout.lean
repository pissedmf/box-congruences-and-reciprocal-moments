module

public import BeyondBox.LocalTitchmarsh.Weights
public import BeyondBox.MarkedComparison.Success
public import BeyondBox.MarkedComparison.Subbox
public import BeyondBox.MarkedComparison.Retained

/-!
# Feeding the analytic estimates through the marked prime comparison
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.MarkedComparison

variable {ι κ γ β τ : Type*} [Fintype ι] [Fintype κ] [Fintype β]
    {Q : ℕ} {I : ι → Segment} {S : Search (Option ι)}
    {A : Atlas S (ambient Q I) κ γ β τ} {s : ℤ}

def kernel (A : Atlas S (ambient Q I) κ γ β τ) (x : State Q I) (b : β) :=
  A.K x.val b

/-- This is the same analytic hypothesis for the primary and reserve searches. -/
structure Analytic (A : Atlas S (ambient Q I) κ γ β τ) (s : ℤ) where
  X : ℕ
  w : ℕ
  w₀ : ℕ
  P : ℝ
  domain : ∀ x ∈ ambient Q I, (∏ i, x i) ∈ Icc 1 X
  positive : 0 < P
  above : A.above w₀
  low : 1 ≤ w₀
  high : w₀ ≤ X
  shift : 0 < s.natAbs
  cutoff : s.natAbs ≤ w
  small : displacement w (X*s.natAbs) ≤ 1/2
  charts : ∀ u, ((A.cut u).chart (fun _ h => (mem_Icc.mp (domain _ h)).1)).Inputs s X w

namespace Analytic

variable (d : Analytic A s)

def cost :=
  (∑ u ∈ A.index, (d.charts u).cost) +
    repeatCost s d.X d.w d.w₀ (Fintype.card (Option ι)) d.P

theorem bound (hq : 0 < Q) : recordNorm (kernel A) (μ s) (ν s) ≤ d.cost := by
  unfold recordNorm
  simp_rw [model_identity hq d.shift]
  exact success_comparison A d.domain d.positive d.above d.low d.high d.shift d.cutoff
    d.small d.charts

end Analytic

theorem kernel_success {F : Finset (State Q I)}
    (hf : ∀ x : State Q I, x ∈ F ↔ ¬A.success x.val) :
    Success (kernel A) F := by
  refine ⟨fun t b => A.nonneg t.val b, fun t => ?_⟩
  unfold kernel
  simp only [A.row, hf, ite_not]

theorem kernel_reserve {F D : Finset (State Q I)}
    (hf : ∀ x : State Q I, x ∈ F \ D ↔ A.success x.val) (x : State Q I) :
    ∑ b, kernel A x b = if x ∈ F \ D then 1 else 0 := by
  unfold kernel
  simp only [A.row, hf]

end BeyondBox.LocalTitchmarsh

end

/-!
# The actual success kernel determines the entire joint test
-/

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.MarkedComparison ArithmeticFunction

theorem kernel_decoder {α β δ : Type*} (K : α → β → ℝ) (f : α → Option δ)
    (h : ∀ a a' b, K a b ≠ 0 → K a' b ≠ 0 → f a = f a') :
    ∃ d : β → Option δ, ∀ a b, K a b ≠ 0 → d b = f a := by
  refine ⟨fun b => if ht : ∃ a, K a b ≠ 0 then f ht.choose else none, ?_⟩
  intro a b hab
  have ht : ∃ t, K t b ≠ 0 := ⟨a, hab⟩
  dsimp only
  rw [dite_eq_left ht]
  exact h _ _ b ht.choose_spec hab

variable {ι κ γ β τ : Type*} [Fintype ι] [Fintype κ] {Q : ℕ} {I : ι → Segment}
    {U : Finset ℕ} {S : Search (Option ι)}
    {A : Atlas S (ambient Q I) κ γ β τ}

def targetCells (g : ℕ → Subboxes I) (q : ℕ) : Option ι → Finset ℕ
  | none => {q}
  | some i => Ioc (lower (g q).val i) (upper (g q).val i)

theorem targetCells_mem (g : ℕ → Subboxes I) (x : Option ι → ℕ) :
    (∀ i, x i ∈ targetCells g (x none) i) ↔ inside (g (x none)).val (sides x) := by
  rw [inside_iff, lattice, Fintype.mem_piFinset]
  constructor
  · exact fun h i => h (some i)
  · rintro h (_ | i)
    · exact mem_singleton_self _
    · exact h i

theorem retained_mark {x y : State Q I} (hq : 0 < Q) (h : A.matched x.val y.val)
    {w : ℕ} (hw : A.above w) (hp : ∀ p ∈ U, Nat.Prime p ∧ p ≤ w) :
    mark U x = mark U y := by
  refine Prod.ext (funext fun p => funext fun i => ?_) (funext fun i => ?_)
  · exact A.valuation_retained h hw (hp p p.prop).1 (hp p p.prop).2 (some i)
  · have he := A.sign_retained h (some i)
    rw [liouville_apply (positive_entry hq x.prop _).ne',
      liouville_apply (positive_entry hq y.prop _).ne', cardFactors_apply, cardFactors_apply] at he
    change decide (((-1:ℤ) ^ (x.val (some i)).primeFactorsList.length) < 0) =
      decide (((-1:ℤ) ^ (y.val (some i)).primeFactorsList.length) < 0)
    exact decide_eq_decide.mpr (by rw [he])

theorem atlas_decoder (g : ℕ → Subboxes I) (hq : 0 < Q)
    (ha : A.faithful) (hf : ∀ u ∈ A.index, S.coord (A.tag u).1 ≠ none)
    (hr : A.refines none (targetCells g)) {w : ℕ} (hw : A.above w)
    (hp : ∀ p ∈ U, Nat.Prime p ∧ p ≤ w) :
    ∃ f : β → Option (ℕ × Valuations ι U),
      ∀ t b, kernel A t b ≠ 0 → f b = displayed U g t := by
  apply kernel_decoder
  intro t t' b ht ht'
  have hm := A.match_success ha t.prop t'.prop
    ((A.nonneg _ _).lt_of_ne (Ne.symm ht)) ((A.nonneg _ _).lt_of_ne (Ne.symm ht'))
  have he := A.same_coordinate (i := none) hm (fun u hu => (hf u hu).symm)
  have hs := A.matched_subbox hm hf hr
  rw [targetCells_mem, targetCells_mem] at hs
  rw [he] at hs
  unfold displayed observe
  simp only [hs, he, retained_mark hq hm hw hp]

end BeyondBox.LocalTitchmarsh
