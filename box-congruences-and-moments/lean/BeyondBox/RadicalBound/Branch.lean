module

public import BeyondBox.RadicalBound.Source
public import BeyondBox.BranchFactors.Cutoff

/-!
# Reusing the concrete radical comparison for specialization fields
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open Real BoxMoments.Geometry OAI.NumberTheory.Vojta

namespace Branch

variable {τ : Type*} {A : BranchFactors.Reduced τ} {s : ℕ}

/-- Interpret the multiplicative growth condition of the reduced branch form. -/
def growth (A : BranchFactors.Reduced τ) : Growth A.h A.F A.r where
  one_le := A.h_one
  pos := A.nonzero
  cost := max 0 (log A.C)
  nonneg := le_max_left _ _
  upper t := by
    have ht := log_le_log (by exact_mod_cast A.nonzero t : (0 : ℝ) < A.F t) (A.growth t)
    rw [log_mul A.C_pos.ne' (pow_pos (A.h_pos t) _).ne', log_pow] at ht
    linarith only [ht, le_max_right 0 (log A.C)]

theorem weight_eq (A : BranchFactors.Reduced τ) : weight A.h A.F A.r = A.W := by
  funext t
  simp only [weight, BranchFactors.Reduced.W, BranchFactors.radical, Nat.radical_eq_prod_primeFactors]

/-- A direct transfer of both estimates, requiring no choice of residue
encoding or compatibility of lifted heights across representatives. -/
theorem estimates (M : Models A.h A.F A.r 2) (v : TruncatedHeightInequality) :
    BranchFactors.Pointwise A.h A.W ∧ BranchFactors.Dyadic A.h A.W := by
  rw [← weight_eq A]
  constructor
  · intro ε he
    obtain ⟨C, hC, h⟩ := (M.radical (growth A) v ε he).1
    exact ⟨C, hC.le, by simpa using h⟩
  · intro ε he
    obtain ⟨C, hC, h⟩ := (M.radical (growth A) v ε he).2
    exact ⟨C, hC.le, h⟩

def pairs := FixedPair.dataOf BoxMoments.Vojta.compatible

theorem truncated (v : TruncatedHeightInequality) : Truncated pairs :=
  (FixedPair.truncated_iff _).mpr (BoxMoments.Vojta.fixed_pairs v)

/-- Pull the generic open of the line back above a fixed height. -/
def line (M : Models A.h A.F A.r 2) : BranchFactors.Line pairs A where
  Y := M.line.Y.datum
  allowed := ⟨M.line.Y, ⟨M.lineModel⟩, rfl⟩
  lift := M.line.point
  C := max 0 M.line.cost
  pull P hP := by
    obtain ⟨Z, hz, hp, h⟩ := (M.line.Y.eventually_iff P).mp hP
    obtain ⟨E, hE⟩ := M.line.finite Z hz hp
    refine ⟨(∑ t ∈ E, A.h t) + 1, fun t ht => h _ (hE t ?_)⟩
    intro he
    have hsum := single_le_sum (f := A.h) (fun i _ => (A.h_pos i).le) he
    linarith only [ht, hsum]
  canonical t := by
    have h := M.line.canonical t
    norm_num at h
    exact h.trans (add_le_add_right (le_max_right _ _) _)
  count t := by
    have h := log_sum_le (M.line.contacts t)
    rw [Nat.radical_eq_prod_primeFactors] at h
    exact h.trans (le_add_of_nonneg_right (le_max_left _ _))
  ample t := (M.line.ample t).trans (add_le_add_right (le_max_right _ _) _)

def chart (c : Chart τ) : BranchFactors.Chart τ where
  coord := c.coordinate
  mult := c.mult
  bound S := card_le_mul_card_image (f := c.coordinate) S c.mult (fun q _ =>
    c.fibers _ q (fun _ hx => (mem_filter.mp hx).2))

/-- The branch counting code uses one fixed residue labelling for all
products and an exceptional height indexed by the lifted point itself. -/
structure Match (A : BranchFactors.Reduced τ) (D : Diagonal A.h A.F A.r 2 s) where
  invariant : ∀ z w, D.point z = D.point w →
    (∑ i, log (A.h (D.x z i))) = ∑ i, log (A.h (D.x w i))
  residue : ∀ p : ℕ, p.Prime → ∀ u v, A.residue p u = A.residue p v →
    Pair.residue p (D.rep u) = Pair.residue p (D.rep v)

def heights (D : Diagonal A.h A.F A.r 2 s) (y : InteriorPoint D.Y.π D.Y.D) : Set ℝ :=
  {t | ∃ z, D.point z = y ∧ D.metric.effective.height z = t}

/-- One point may have several signed representatives. The supremum
over those lifts still satisfies the canonical comparison since the
sum of their logarithmic heights is independent of the signs. -/
theorem Match.envelope {D : Diagonal A.h A.F A.r 2 s} (m : Match A D)
    (hs : 3 ≤ s) (z : D.Ω) :
    D.metric.effective.height z ≤ sSup (heights D (D.point z)) ∧
    ((A.r : ℝ) - 2) * (∑ i, log (A.h (D.x z i))) +
      ((s : ℝ) - 2) * sSup (heights D (D.point z)) ≤ D.Y.hKD (D.point z) + D.cost := by
  have hs' : 0 < (s : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (show 2 < s by omega))
  let p := ((A.r : ℝ) - 2) * (∑ i, log (A.h (D.x z i)))
  let B := (D.Y.hKD (D.point z) + D.cost - p) / ((s : ℝ) - 2)
  have h : ∀ t ∈ heights D (D.point z), t ≤ B := by
    rintro _ ⟨w, hw, rfl⟩
    have hc := D.canonical w
    rw [discrepancy_eq hs, m.invariant w z hw, hw] at hc
    norm_num at hc
    apply (le_div_iff₀ hs').mpr
    unfold p
    linarith only [hc]
  have hmem : D.metric.effective.height z ∈ heights D (D.point z) := ⟨z, rfl, rfl⟩
  have hup := (le_div_iff₀ hs').mp (csSup_le ⟨_, hmem⟩ h)
  unfold p at hup
  exact ⟨le_csSup ⟨B, h⟩ hmem, by linarith only [hup]⟩

/-- The very same two blowups also supply the comparison interface
for specialization fields. The first coefficient vanishes identically,
so its height representative can be set to zero here. -/
def blowups (D : Diagonal A.h A.F A.r 2 s) (hs : 3 ≤ s)
    (hY : BoxMoments.Vojta.Presentation D.Y) (m : Match A D) :
    BranchFactors.Blowups pairs A s := by
  let B := D.metric.lower.choose
  let C := max B (max D.cost D.slope)
  have hB : B ≤ C := le_max_left _ _
  have hC : D.cost ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hS : D.slope ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have h₀ : 0 ≤ C := D.positive.le.trans hS
  refine {
    Y := D.Y.datum
    allowed := ⟨D.Y, ⟨hY⟩, rfl⟩
    chart := chart (Pair.chart D.rep D.injective D.primitive)
    lifts := fun x y => ∃ z, D.x z = x ∧ D.point z = y
    C := C
    N := D.metric.bad
    first := fun _ => 0
    exceptional := fun y => sSup (heights D y)
    pull := ?_
    canonical := ?_
    count := ?_
    ample := ?_
    contact := ?_ }
  · intro P hP
    obtain ⟨Z, hz, hp, h⟩ := (D.Y.eventually_iff P).mp hP
    obtain ⟨f, hf, hl⟩ := D.lift Z hz hp
    refine ⟨f, hf, fun x hx => ?_⟩
    obtain ⟨z, he, hg⟩ := hl x hx
    exact ⟨D.point z, ⟨z, he, rfl⟩, h _ hg⟩
  · rintro x y ⟨z, rfl, rfl⟩
    have hc := (m.envelope hs z).2
    rw [← mul_sum, mul_zero, add_zero]
    exact hc.trans (add_le_add_right hC _)
  · rintro x y ⟨z, rfl, rfl⟩
    have hn := count_le_sum D.Y (D.point z) (fun i => A.F (D.x z i)) (D.contacts z)
    simp only [Nat.radical_eq_prod_primeFactors] at hn
    exact hn.trans (le_add_of_nonneg_right h₀)
  · rintro x y ⟨z, rfl, rfl⟩
    exact (D.ample z).trans (add_le_add
      (mul_le_mul_of_nonneg_right hS (sum_nonneg fun i _ => log_nonneg (A.h_one _))) hC)
  · rintro x y ⟨z, rfl, rfl⟩ p hp hN hf hr
    have he := D.metric.lower.choose_spec.2 z p hp hN hf
      (fun i k => m.residue p hp _ _ (hr i k))
    exact he.trans (add_le_add (m.envelope hs z).1 hB)

/-- The complete input for the height tails of the specialization paper. -/
def models (M : Models A.h A.F A.r 2) (h : ∀ s hs, Match A (M.product s hs)) :
    BranchFactors.Models pairs A where
  line := line M
  tuples s hs := blowups (M.product s hs) hs (M.productModel s hs) (h s hs)

end Branch

end BeyondBox.RadicalBound
