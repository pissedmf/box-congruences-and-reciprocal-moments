module

public import BeyondBox.SquareAlgebra.Wedge
public import BeyondBox.SquareAlgebra.LocalBounds

/-!
# Height of the logarithmic determinant via the section and product formula
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open BoxMoments BoxMoments.Sections MvPolynomial Filter

variable {s : ℕ} {I : Ideal (Equations s)}

/-- Filter of sets containing a basic open of the component. It may be
improper when rational points are not Zariski dense. -/
def chartFilter (h : I.IsPrime) : Filter (Tuple s) where
  sets := {U | ∃ P ∉ I, ∀ t : Tuple s, I ≤ RingHom.ker (eval t) → eval t P ≠ 0 → t ∈ U}
  univ_sets := ⟨1, h.one_notMem, fun _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨P,hP,hu⟩ hs
    exact ⟨P,hP,fun t ht h' => hs (hu t ht h')⟩
  inter_sets := by
    rintro _ _ ⟨P,hP,hu⟩ ⟨Q,hQ,hv⟩
    refine ⟨P*Q,h.mul_notMem hP hQ,fun t ht h' => ?_⟩
    rw [map_mul, mul_ne_zero_iff] at h'
    exact ⟨hu t ht h'.1, hv t ht h'.2⟩

/-- Local negative log norms of generators. -/
structure MetricData (s : ℕ) where
  canonical : Tuple s → Frame
  pole : Tuple s → Frame
  coordinate : Tuple s → Fin s → Frame
  ample : Tuple s → ℝ
  counting : Tuple s → Frame

namespace MetricData

def datum (M : MetricData s) (h : I.IsPrime) : Geometry.Datum where
  Point := Tuple s
  generic := chartFilter h
  canonical := total ∘ M.canonical
  count := total ∘ M.counting
  ample := M.ample

def sectionFrame (M : MetricData s) {e : ℕ} (a : Fin e → Slot s) (t : Tuple s) : Frame :=
  M.canonical t + M.pole t - (2 : ℝ) • (∑ j, M.coordinate t (a j).1)

/-- A positive tensor power is allowed, so this applies to the third
power on the degree-three projective embedding. -/
def Metrizes (M : MetricData s) (h : I.IsPrime) {K : Type} [Field K] (z : Slot s → K) : Prop :=
  ∀ e : ℕ, ∀ a : Fin e → Slot s, TopWedge z a →
    Nonempty (Sections.Realization (M.datum h) (M.sectionFrame a))

theorem exterior {K : Type} [Field K] [CharZero K] {M : MetricData s}
    {h : I.IsPrime} {z : Slot s → K} (hM : M.Metrizes h z)
    (hf : ∀ i, Icosahedron.F (z (i,false)) (z (i,true)) ≠ 0)
    (e : ℕ) (a : Fin e → Slot s) (ha : Function.Injective a)
    (hi : LinearIndependent K (forms z ∘ a))
    (hs : Submodule.span K (Set.range (forms z ∘ a)) = Submodule.span K (Set.range (forms z))) :
    ∃ Q ∉ I, ∃ c : ℝ, ∀ t : Tuple s, I ≤ RingHom.ker (eval t) → eval t Q ≠ 0 →
      2 * (∑ j, total (M.coordinate t (a j).1)) ≤ total (M.canonical t) + total (M.pole t) + c := by
  obtain ⟨w⟩ := hM _ a (top_wedge_of_independent hf ha hi hs)
  obtain ⟨c, hc⟩ := w.lower
  change ∃ Q ∉ I, ∀ t : Tuple s, I ≤ RingHom.ker (eval t) → eval t Q ≠ 0 →
    -c ≤ total (M.sectionFrame a t) at hc
  obtain ⟨Q,hQ,hu⟩ := hc
  refine ⟨Q,hQ,c,fun t ht h' => ?_⟩
  have hb := hu t ht h'
  simp only [sectionFrame, map_sub, map_add, map_smul, smul_eq_mul, map_sum] at hb
  linarith

end MetricData
end BeyondBox.SquareAlgebra
