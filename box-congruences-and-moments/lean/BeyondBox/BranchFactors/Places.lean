module

public import BeyondBox.BranchFactors.GoodIntegral

/-!
# From one-prime discriminant data to a finite positive product
-/

@[expose] public section

noncomputable section

section

open Filter Real MeasureTheory
open scoped Classical

namespace BeyondBox.BranchFactors

variable {m : ℕ} {ω : ℝ} {ι : Type*} [Fintype ι]

/-- A measured primitive chart at a prime. The fixed bad primes may have
different depth constants. The good primes are controlled more precisely
by their separated projective lifts. -/
structure Place (p : Nat.Primes) (m : ℕ) where
  Base : Type
  measurable : MeasurableSpace Base
  μ : @Measure Base measurable
  finite : @IsFiniteMeasure Base measurable μ
  nonzero : letI : MeasurableSpace Base := measurable
            NeZero μ
  depth : Base → ℕ
  discriminant : Base → ℕ
  degree : Base → ℕ
  majorant : ∀ x, degree x ≤ m * depth x
  depth_meas : letI : MeasurableSpace Base := measurable
               Measurable depth
  growth : ℝ
  tail : letI : MeasurableSpace Base := measurable
         ∀ n : ℕ, μ.real {x | n ≤ depth x} ≤ growth * (p.val:ℝ)^(-(n:ℝ))
  measurableWeight : letI : MeasurableSpace Base := measurable
                     ∀ w : ℝ, AEStronglyMeasurable
                       (localWeight (p.val:ℝ) w degree discriminant) μ

namespace Place

attribute [local instance] measurable finite nonzero

variable {p : Nat.Primes} (D : Place p m)

def factor (ω : ℝ) :=
  ∫ x, localWeight (p.val:ℝ) ω D.degree D.discriminant x ∂D.μ

def Regular (ω : ℝ) (c : ι → Pattern m) (roots : ι → ℕ) : Prop :=
  Nonempty (GoodStrata D.μ (localWeight (p.val:ℝ) ω D.degree D.discriminant)
    (p.val:ℝ) ω c roots)

theorem factor_pos (hw : 0 ≤ ω) (hθ : ω * m < 1) : 0 < D.factor ω :=
  (local_integral (by exact_mod_cast p.prop.two_le) hw hθ D.depth_meas D.tail
    D.majorant (D.measurableWeight ω)).2

theorem factor_eq (hw : 0 ≤ ω) (hθ : ω * m < 1) {c : ι → Pattern m} {roots : ι → ℕ}
    (hg : D.Regular ω c roots) : D.factor ω = goodIntegral (p.val:ℝ) ω c roots := by
  obtain ⟨Q⟩ := hg
  exact Q.evaluate (by exact_mod_cast p.prop.two_le)
    (local_integral (by exact_mod_cast p.prop.two_le) hw hθ D.depth_meas D.tail
      D.majorant (D.measurableWeight ω)).1

/-- The product over actual local integrals, with a finite set of
exceptions to the root count and good-depth decomposition. -/
theorem product (A : ∀ p : Nat.Primes, Place p m)
    (hw : 0 ≤ ω) (hθ : ω * m < 1) (c : ι → Pattern m)
    (roots : Nat.Primes → ι → ℕ) (r : ℕ)
    (hg : ∀ᶠ p : Nat.Primes in cofinite, (A p).Regular ω c (roots p) ∧
      ∑ i, roots p i ≤ r) :
    Summable (fun p => |(A p).factor ω - 1|) ∧ Multipliable (fun p => (A p).factor ω) ∧
      0 < ∏' p, (A p).factor ω := by
  refine positive_product hw hθ c roots r (fun p => (A p).factor_pos hw hθ) ?_
  filter_upwards [hg] with p h
  exact ⟨(A p).factor_eq hw hθ h.1,h.2⟩

end Place

end BeyondBox.BranchFactors

end

/-!
## Deriving the good correction from lifted roots and tame specialization
-/

section

open Finset MeasureTheory Real
open scoped Classical

namespace BeyondBox.BranchFactors

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    {p ω : ℝ} {m : ℕ} {c : ι → Pattern m} {roots : ι → ℕ} {v d : Ω → ℕ}

/-- The values at off-domain vectors can all be set to zero. A branch
point in every lift of an orbit can also be given depth zero there. -/
structure Depths (D : Towers μ p roots) (c : ι → Pattern m) (v d : Ω → ℕ) where
  depth : ι → Ω → ℕ
  threshold : ∀ i x n, x ∈ D.set i n ↔
    (depth i x = 0 ∧ x ∈ D.set i 0) ∨ n+2 ≤ depth i x
  delta : ∀ x, v x = ∑ i, (c i).index * depth i x
  tame : ∀ x, d x = ∑ i, (c i).powerIndex (depth i x)

namespace Depths

variable {D : Towers μ p roots} (A : Depths D c v d)

theorem cell_iff (i : ι) (n : ℕ) (x : Ω) : x ∈ D.exactCell (i,n) ↔ A.depth i x = n+2 := by
  change x ∈ D.set i n ∧ x ∉ D.set i (n+1) ↔ _
  rw [A.threshold,A.threshold i x (n+1)]
  by_cases h : A.depth i x = 0
  · simp [h]
  · simp only [h,false_and,false_or]
    omega

theorem shallow_index (i : ι) (x : Ω) (h : ∀ n, x ∉ D.exactCell (i,n)) :
    (c i).index * A.depth i x = (c i).powerIndex (A.depth i x) := by
  have hn := h (A.depth i x - 2)
  rw [A.cell_iff] at hn
  rcases (show A.depth i x = 0 ∨ A.depth i x = 1 by omega) with h'|h' <;> simp [h']

include A in
theorem shallow (x : Ω) (h : x ∉ ⋃ j, D.exactCell j) : v x = d x := by
  rw [A.delta,A.tame]
  exact sum_congr rfl fun i _ => A.shallow_index i x fun n he =>
    h (Set.mem_iUnion.mpr ⟨(i,n),he⟩)

include A in
theorem deep (i : ι) (n : ℕ) (x : Ω) (h : x ∈ D.exactCell (i,n)) :
    (v x:ℝ) - d x = ((c i).index:ℝ) * ↑(n+2) - (c i).powerIndex (n+2) := by
  rw [A.delta,A.tame,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  rw [sum_eq_single i]
  · rw [(A.cell_iff i n x).mp h,Nat.cast_mul]
  · intro j _ hj
    have ha : ∀ k, x ∉ D.exactCell (j,k) := fun k hk =>
      Set.disjoint_left.mp (D.exactCell_disjoint (show (j,k) ≠ (i,n) from
        fun he => hj (congrArg Prod.fst he))) hk h
    rw [A.shallow_index j x ha,sub_self]
  · simp

def strata [IsFiniteMeasure μ] (ω : ℝ) (hμ : μ.real Set.univ = 1 - p ^ (-2:ℝ)) :
    GoodStrata μ (localWeight p ω v d) p ω c roots :=
  D.strata c hμ (fun x hx => by simp [localWeight,A.shallow x hx])
    (fun i n x hx => by rw [localWeight,A.deep i n x hx])

end Depths

end BeyondBox.BranchFactors

end
