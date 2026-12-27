module

public import BeyondBox.TwistKummer.Families

/-!
# From the Kummer surface to finitely many fixed binary covers
-/

@[expose] public section

noncomputable section

open Finset Filter Real BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.TwistKummer

variable {I D E : Type*} [Fintype I] [Nonempty I] [AddCommGroup E]
  {e : Evaluation E} {A B : ℤ} {positive : Bool} {pairs : Datum → Prop}

/-- The pullback of a product height suffices here. For dominating
strata the rational inverse estimate holds off a proper closed subset. -/
def projectHeight {f : ℚ → ℚ} (p : Kummer f) : ℝ :=
  max (log (naive p.u)) (log (naive p.v))

theorem projectHeight_nonneg {f : ℚ → ℚ} (p : Kummer f) : 0 ≤ projectHeight p :=
  (Real.log_nonneg (one_le_naive p.u)).trans (le_max_left _ _)

/-- Fixed algebraic-geometric and Mordell–Weil input. Truncated Vojta
is supplied separately at the theorem statement. -/
structure Geometry (pairs : Datum → Prop) (A B : ℤ) (I : Type*) [Fintype I] (e : Evaluation E) where
  J : Type
  Γ : Type
  proper : Set (Kummer (cubic A B)) → Prop
  δ : Kummer (cubic A B) → Kummer (cubic A B) → ℝ
  strata : Strata J pairs proper projectHeight δ
  atlas : Atlas δ
  curves : Curves Γ I proper
  fixed : FixedTwists (cubic A B) I
  noLine : NoLine A B
  jacobians : JacobianInput e (cubic A B) I

theorem Geometry.capture (G : Geometry pairs A B I e) (hv : Truncated pairs)
    {label : Points (cubic A B) I → D} (hl : Points.ReadsPair label) {ρ : ℝ} (hr : 0 < ρ) :
    Captured label Within ρ (Valid e positive)
      (Uses (positive := positive) (e := e)) Set.univ := by
  obtain ⟨Z, hz, hs⟩ := repulsion G.strata G.atlas hv projectHeight_nonneg hr
  have small (i : I) : Sparse label Within ρ {p | p.project i ∉ Z} := by
    refine hs.via Points.orientation (fun p q ↦ p.project i = q) ?_ ?_
    · intro b _ p hp h
      exact ⟨p.project i, hp, max_le (h none) (h (some i)), rfl⟩
    · exact fun p q _ hp hq ho ↦ hl p q i (hp.trans hq.symm) ho
  have any := Sparse.family (u := univ) (L := fun i ↦
    {p : Points (cubic A B) I | p.project i ∉ Z}) fun i _ ↦ small i
  have rest := G.curves.capture (label := label) (positive := positive) G.noLine
    G.jacobians G.fixed hr hz
  apply ((Captured.cost any).union rest).mono
  intro p _
  by_cases h : ∀ i, p.project i ∈ Z
  · exact Or.inr h
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact Or.inl ⟨i, mem_univ _, hi⟩

/-- The uniform upper bound on the naive x-height follows from the
fixed-curve canonical comparison after twisting. -/
def HeightComparison (A B : ℤ) (canonical : ℤ → ℚ → ℚ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℤ, Squarefree d → ∀ x y : ℚ, y ≠ 0 →
    (d:ℚ) * y^2 = cubic A B x → log (naive x) ≤ 2 * canonical d x y + C

def Tests {f : ℚ → ℚ} (e : Evaluation E) (positive : Bool)
    (canonical : ℤ → ℚ → ℚ → ℝ) (c : ℝ) (R : ℝ → Finset (Points f I)) : Prop :=
  ∀ᶠ X in atTop, ∀ p ∈ R X, Valid e positive p ∧
    ∀ i, canonical p.d (p.x i) (p.y i) ≤ c * log X

variable {canonical : ℤ → ℚ → ℚ → ℝ} {c : ℝ}

private abbrev fallback (L : Type*) : DecidableEq L := inferInstance

theorem Geometry.support [d : DecidableEq D] (G : Geometry pairs A B I e) (hv : Truncated pairs)
    (hc : 0 < c) (hh : HeightComparison A B canonical)
    {R : ℝ → Finset (Points (cubic A B) I)} (ht : Tests e positive canonical c R)
    {label : Points (cubic A B) I → D} (hl : Points.ReadsPair label) :
    Supported (fun X ↦ (R X).image label)
      (fun t : Admissible e (cubic A B) I positive ↦ fun X ↦
        ((R X).filter (Uses t)).image label) := by
  obtain rfl := Subsingleton.elim d (fallback D)
  obtain ⟨C, hC, h⟩ := hh
  refine Captured.supported (fun _ hr ↦ G.capture (positive := positive) hv hl hr)
    (show 0 < 2*c by positivity) hC ?_
  filter_upwards [ht] with X hx
  intro p hp
  refine ⟨(hx p hp).1, ?_⟩
  intro i
  exact (h p.d p.squarefree _ _ (p.nz i) (p.on_twist i)).trans
    (by linarith only [(hx p hp).2 i])

/-- D06, support of twists of arbitrary fixed rank r = |I| + 1. -/
theorem support_twists (G : Geometry pairs A B I e) (hv : Truncated pairs)
    (hc : 0 < c) (hh : HeightComparison A B canonical)
    {R : ℝ → Finset (Points (cubic A B) I)} (ht : Tests e positive canonical c R) :
    Supported (fun X ↦ (R X).image Points.d)
      (fun t : Admissible e (cubic A B) I positive ↦ fun X ↦
        ((R X).filter (Uses t)).image Points.d) :=
  G.support hv hc hh ht (label := Points.d) Points.reads_twist

/-- D06, the stronger exceptional bound for ordered independent pairs. -/
theorem support_pairs (G : Geometry pairs A B Unit e) (hv : Truncated pairs)
    (hc : 0 < c) (hh : HeightComparison A B canonical)
    {R : ℝ → Finset (Points (cubic A B) Unit)} (ht : Tests e positive canonical c R) :
    Supported R (fun t : Admissible e (cubic A B) Unit positive ↦ fun X ↦ (R X).filter (Uses t)) := by
  simpa only [image_id] using G.support hv hc hh ht (label := id) Points.reads_ordered_pair

end BeyondBox.TwistKummer
