module

public import BeyondBox.SquareAlgebra.Metric

/-!
# From a metrized resolution to the repetition chart
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open BoxMoments.Sections Icosahedron Filter Real MvPolynomial

variable {s : ℕ} {I : Ideal (Equations s)} {ok : ℝ → Triple → Prop}

structure PlaceBounds (M : MetricData s) (S : Finset ℕ) (b : ℕ → ℝ) (c H : ℝ)
    (x : Fin s → Triple) : Prop where
  ample : M.ample (point x) ≤ c * log H + c
  coordinate : ∀ i, log (coordinateSize (x i))/3 - c ≤ total (M.coordinate (point x) i)
  arch : (M.pole (point x)).1 ≤ c
  bad : ∀ p ∈ S, (M.pole (point x)).2 p ≤ b p
  good : ∀ p ∉ S, (∀ i, GoodReduction (x i) p) → (M.pole (point x)).2 p = 0
  archCount : (M.counting (point x)).1 ≤ c
  finiteCount : ∀ p ∈ (M.counting (point x)).2.support, p.Prime ∧
    (M.counting (point x)).2 p ≤ log (p : ℝ) ∧ (p ∈ S ∨ ∃ i, Hits (x i) p)

/-- Geometry still needed on a resolved support. The local comparisons
are on independent tuples, without a common-n or square-divisor hypothesis. -/
structure Atlas (ok : ℝ → Triple → Prop) (I : Ideal (Equations s)) where
  prime : I.IsPrime
  K : Type
  [instField : Field K]
  [instCharZero : CharZero K]
  z : Slot s → K
  generic : ∀ P : Equations s, aeval z P = 0 ↔ P ∈ I
  M : MetricData s
  sections : M.Metrizes prime z
  S : Finset ℕ
  small : ∀ p ∉ S, 5 ≤ p
  b : ℕ → ℝ
  c : ℝ
  Q : Equations s
  dense : Q ∉ I
  localBounds : ∀ᶠ H : ℝ in atTop, ∀ x : Fin s → Triple, (∀ i, ok H (x i)) →
    I ≤ RingHom.ker (eval (point x)) → eval (point x) Q ≠ 0 → PlaceBounds M S b c H x

namespace Atlas

def heightConstant (D : Atlas ok I) : ℝ :=
  max (lower_coordinate_height.choose + D.c)
    (max D.c (max (D.c + ∑ p ∈ D.S, D.b p) (D.c + ∑ p ∈ D.S, |log p|)))

theorem compare (D : Atlas ok I) (hb : IntegralBox ok) :
    ∀ᶠ H : ℝ in atTop, ∀ x : Fin s → Triple, (∀ i, ok H (x i)) →
      I ≤ RingHom.ker (eval (point x)) → eval (point x) D.Q ≠ 0 →
      (∀ i, log H - D.heightConstant ≤ total (D.M.coordinate (point x) i)) ∧
      total (D.M.pole (point x)) ≤ D.heightConstant ∧
      D.M.ample (point x) ≤ D.heightConstant * log H + D.heightConstant ∧
      ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ ∃ i, Hits (x i) p) ∧
        total (D.M.counting (point x)) ≤ (∑ p ∈ P, log p) + D.heightConstant := by
  filter_upwards [D.localBounds, eventually_gt_atTop (1:ℝ)] with H hl hH x hx ht hq
  have h := hl x hx ht hq
  have he : lower_coordinate_height.choose + D.c ≤ D.heightConstant := le_max_left _ _
  have h' : max D.c (max (D.c + ∑ p ∈ D.S, D.b p) (D.c + ∑ p ∈ D.S, |log p|)) ≤
      D.heightConstant := le_max_right _ _
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h'
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp h₂
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · have hcoord := lower_coordinate_height.choose_spec H (zero_lt_one.trans hH) (x i)
      (hb.lower _ _ (hx i))
    linarith only [he, hcoord, h.coordinate i]
  · exact (bounded_pole D.S D.b h.arch h.bad D.small h.good
      (fun _ hp i => hb.regular (hx i) hp)).trans h₂
  · exact h.ample.trans (add_le_add (mul_le_mul_of_nonneg_right h₁ (log_nonneg hH.le)) h₁)
  · obtain ⟨T,hT,ht⟩ := truncated_support D.S h.archCount h.finiteCount
    exact ⟨T,hT,ht.trans (by gcongr)⟩

def chart (D : Atlas ok I) (hb : IntegralBox ok) (ho : ∀ i, branchAt i ∉ I) :
    Chart ok I where
  K := D.K
  instField := D.instField
  instCharZero := D.instCharZero
  z := D.z
  generic := D.generic
  canonical := total ∘ D.M.canonical
  ample := D.M.ample
  pole := total ∘ D.M.pole
  counting := total ∘ D.M.counting
  coordinate := fun t i => total (D.M.coordinate t i)
  comparison := D.Q
  dense := D.dense
  B := D.heightConstant
  compare := D.compare hb
  exterior := by
    let : Field D.K := D.instField
    let : CharZero D.K := D.instCharZero
    refine MetricData.exterior D.sections ?_
    intro i
    rw [← aeval_branchAt]
    exact mt (D.generic _).mp (ho i)

end Atlas

/-- One can supply the geometric data before summing any local terms.
Truncation is used solely as the final fixed-pair height input. -/
theorem models_of_atlases {κ : ℝ} (hb : IntegralBox ok)
    (h : ∀ s : ℕ, 0 < s → 10 < (2 - κ) * s → ∀ I : Ideal (Equations s), I.IsPrime →
    ∀ ho : ∀ i, branchAt i ∉ I,
    (∃ Q ∉ I, ∀ t : Tuple s, I ≤ RingHom.ker (eval t) → eval t Q = 0) ∨
    ∃ D : Atlas ok I, Truncated (D.chart hb ho)) (C : ℝ) : Models ok κ C := by
  intro s hs hsl I hi ho
  rcases h s hs hsl I hi ho with h | ⟨D, hD⟩
  · exact .inl h
  · exact .inr ⟨D.chart hb ho,hD⟩

end BeyondBox.SquareAlgebra
