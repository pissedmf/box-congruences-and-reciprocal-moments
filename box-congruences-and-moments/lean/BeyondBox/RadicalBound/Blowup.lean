module

public import BeyondBox.RadicalBound.Line

/-!
# Height comparisons for a double blowup from divisor data
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open Real BoxMoments.Geometry

variable {A : Type} {height : A → ℝ} {F : A → ℕ} {n j s r : ℕ} {u : Form height F n}

/-- On each fixed inverse chart, use the height machine for a finite
family of divisors. The identification of the log canonical class is
in terms of the orders in the chosen ordinary charts. -/
structure BlowupPresentation (u : Form height F n) (r s : ℕ) where
  Y : FixedPair
  model : BoxMoments.Vojta.Presentation Y
  inverse : Affine Y s
  ample : Ample inverse
  contact : ∀ z : Domain u inverse, ∀ p ∈ Y.contacts (Domain.point z),
    ∃ i, u.reduces p (z.val i)
  size : ℕ
  theory : BoxMoments.Birational.Theory (Domain u inverse) (Fin size)
  hyperplane : ∀ i, Hyperplane theory u (fun z => z.val i)
  first : Order s 1 s
  priorHeight : Domain u inverse → ℝ
  prior : Bundle theory priorHeight
  second : Order (s - 1) 0 0
  exceptional : BoxMoments.Birational.Section (Domain u inverse)
  divisor : Fin size → ℤ
  represents : theory.represents divisor exceptional.frame
  bad : ℕ
  ideal : BoxMoments.Birational.Generators exceptional
    (fun p z => bad < p ∧ ∀ i, ¬ p ∣ F (z.val i))
    (differences u.rep (fun z => z.val))
  canonical : Bundle theory (fun z => Y.hKD (Domain.point z))
  canonical_class : canonical.divisor = ((r : ℤ) - 2) • (∑ i, (hyperplane i).divisor) +
    first.ord • prior.divisor + second.ord • divisor

namespace BlowupPresentation

variable (D : BlowupPresentation u r s)

/-- Use the ample embedding on the chosen inverse chart and the fixed
coordinates to get a bound uniform in all rational denominators. -/
theorem ample_le : ∃ m b : ℝ, 0 < m ∧ ∀ z : Domain u D.inverse,
    D.Y.hA (Domain.point z) ≤ m * (∑ i, log (height (z.val i))) + b := by
  obtain ⟨m, b, hm, h⟩ := D.ample.upper
  refine ⟨m, b, hm, fun z => ?_⟩
  rw [← Domain.log_sum z]
  exact h _ z.property

/-- Compare metrized representatives after forming the tensor product
of the actual pullbacks and exceptional multiples. -/
theorem canonical_le (hd : (r : ℤ) - 2 = (n : ℤ) - j) : ∃ B : ℝ, ∀ z : Domain u D.inverse,
    ((n : ℝ) - j) * (∑ i, log (height (z.val i))) +
    discrepancy D.first D.second (D.priorHeight z) (D.exceptional.effective.height z) ≤
      D.Y.hKD (Domain.point z) + B := by
  let H := Bundle.sum (h := fun i (z : Domain u D.inverse) => log (height (z.val i)))
    (fun i => (D.hyperplane i).bundle)
  let E := Bundle.ofSection D.exceptional D.divisor D.represents
  let K := ((H.multiple ((n : ℤ) - j)).add (D.prior.multiple D.first.ord)).add
    (E.multiple D.second.ord)
  have hclass := D.canonical_class
  rw [hd] at hclass
  have he : K.divisor = D.canonical.divisor := hclass.symm
  obtain ⟨B, -, h⟩ := K.upper D.canonical he
  exact ⟨B, fun z => by
    simpa only [Int.cast_sub, Int.cast_natCast, discrepancy, add_assoc] using h z⟩

/-- Pass from generators and their integral relations to local frames. -/
def metric (hs : 3 ≤ s) :
    ExceptionalMetric u.rep F (fun z : Domain u D.inverse => z.val) := by
  let : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  exact ⟨D.bad, D.exceptional.norm, D.exceptional.effective, D.ideal.frames⟩

def diagonal (hd : (r : ℤ) - 2 = (n : ℤ) - j) (hs : 3 ≤ s) : Diagonal height F n j s where
  Y := D.Y
  rep := u.rep
  injective := u.injective
  primitive := u.primitive
  Ω := Domain u D.inverse
  x := fun z => z.val
  point := Domain.point
  inverse := D.inverse
  realize t h := ⟨⟨t, h⟩, rfl, rfl⟩
  contacts z p hp := by
    obtain ⟨i, hi⟩ := D.contact z p hp
    exact ⟨i, u.contact (D.Y.prime _ _ hp) hi⟩
  first := D.first
  second := D.second
  priorHeight := D.priorHeight
  metric := D.metric hs
  cost := max (D.canonical_le hd).choose D.ample_le.choose_spec.choose
  slope := D.ample_le.choose
  positive := D.ample_le.choose_spec.choose_spec.1
  canonical z := ((D.canonical_le hd).choose_spec z).trans (add_le_add_right (le_max_left _ _) _)
  ample z := (D.ample_le.choose_spec.choose_spec.2 z).trans (add_le_add_right (le_max_right _ _) _)

end BlowupPresentation

/-- The geometric data for one primitive parametrization. No power
saving, height comparison inequality or radical estimate is included. -/
structure Presented (u : Form height F n) (r : ℕ) where
  line : LinePresentation u r
  tuples : ∀ s, 3 ≤ s → BlowupPresentation u r s

namespace Presented

variable (P : Presented u r)

def models (hd : (r : ℤ) - 2 = (n : ℤ) - j) : Models height F n j where
  line := P.line.line hd
  lineModel := P.line.model
  product s hs := (P.tuples s hs).diagonal hd hs
  productModel s hs := (P.tuples s hs).model

include P in
theorem estimates (hd : (r : ℤ) - 2 = (n : ℤ) - j)
    (v : OAI.NumberTheory.Vojta.TruncatedHeightInequality) :
    Pointwise height F n j ∧ Density height F n j :=
  (P.models hd).estimates u.growth v

end Presented

end BeyondBox.RadicalBound
