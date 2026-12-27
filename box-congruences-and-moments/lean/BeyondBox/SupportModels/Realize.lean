module

public import BeyondBox.SupportModels.Cover
public import BeyondBox.SupportModels.Ready
public import BeyondBox.BaseCase.Conclusion

/-!
# Realizing all support models from chart and cover data
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

open BeyondBox.BaseCase BeyondBox.Sparse BeyondBox.Height

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (W j)]
  {Λ : Finset (J → ℕ)} {θ : J → ℝ} {K N d r : ℕ} {δ σ : ℝ}
  {X : Inputs D W} {V : Fibre X.S (Σ j, D j)}
  {L : Layout ι W Λ} {B : Base V} {G : B.Chart r (L.Slots D)}
  {O : G.Y.datum.Point → Prop} {A : G.Lifts O}

variable {pairs : FixedPair → Prop} {R : Relative.Resolution pairs G}

namespace Cover

variable (Y : Cover L B R θ K N) (A) (σ)

theorem specializes :
    Specializes X (Y.system δ) (Sampling.along A (Accept L X K σ)) (Sampling.idx A)
      (Y.H.heights A) := by
  refine ⟨Sampling.large _ _,Y.H.rules _ _ (fun _ h => h.size.1),
    fun j γ hγ U => Y.H.same _ _ _ _ (Y.permutation j γ hγ U),?_⟩
  intro j U hU
  obtain ⟨c,hc,bad,hm⟩ := Y.metric j U hU
  refine ⟨c + Real.log (Exterior.upper (D j)) + bad.card * c,?_⟩
  filter_upwards [Sampling.valid A (Accept L X K σ),
    (ordinary_lift A (Accept L X K σ)).eventually hm,
    avoid_bad (A := A) (K := K) (σ := σ) bad,
    avoid_bad (A := A) (K := K) (σ := σ) Y.ideals.frames.bad] with w hw hz hb he
  let z := Sampling.view A w
  let p := X.S.N z.i
  have hp : p.Prime := (X.prime z.i).out
  obtain ⟨Q⟩ := hz p hp hb (X.g z.i j)
  have hu : Y.ideals.corrected.norm p (here A w) = (p:ℝ)⁻¹ := by
    refine Y.ideals.order hp he _ (B.prime_eq z.i) (fun i => (hw.valid i).2) ?_
    rintro ⟨i,k⟩
    exact (hw.valid i).1 k
  obtain ⟨b,hb'⟩ := hw.recorded
  exact ⟨Q.frame hc (Local.width_le hw.inside j) (Local.reduce L hb' j) hu⟩

include Y in
theorem realize (hr : 3 ≤ r) :
    ∃ H : L.Data (FixedPair.dataOf pairs) X θ K N r δ σ B.D.E.P.slope,
      L.Realizes V H := by
  obtain ⟨A⟩ := G.lifts (Eventually.of_forall (fun _ => True.intro))
  obtain ⟨H⟩ := Y.H.diagonal Y.coordinates Y.ideals.Z (Height.weight ι δ)
    A (Accept L X K σ) σ hr (fun _ => rfl) (fun _ h => h.size)
  let H' : L.Data (FixedPair.dataOf pairs) X θ K N r δ σ B.D.E.P.slope :=
    ⟨Y.system δ,Sampling.Space A,Sampling.along A (Accept L X K σ),
      Sampling.idx A,Y.H.heights A,Y.specializes (A := A) (σ := σ),H⟩
  exact ⟨H',fun _ h => liftOpen (A := A) (K := K) (σ := σ) h⟩

end Cover

/-- A simultaneous geometric input for the prepared affine graph. The
base is chosen once and the remaining data may depend on the number of
copies. No lifting statement on arithmetic tuples occurs in this input. -/
def GeometryInput (pairs : FixedPair → Prop) (L : Layout ι W Λ)
    (D : J → Type*) [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    (θ : J → ℝ) (K N : ℕ) :=
  ∀ (S : Scale) (V : Fibre S (Σ j, D j)) (B : Base V)
    (r : ℕ), 3 ≤ r → ∀ P : B.Prepared r (L.Slots D), Ready.Conditions L B P K N →
      ∃ C : Relative.Compactification P, ∃ R : Relative.Resolution pairs C.chart,
        Nonempty (Cover L B R θ K N)

theorem models (h : GeometryInput pairs L D θ K N) (σ : ℝ) :
    L.Models (FixedPair.dataOf pairs) D θ K N δ σ := by
  intro X V
  obtain ⟨B⟩ := prepare V
  refine ⟨B.D.E.P.slope,fun r hr => ?_⟩
  let P : B.Prepared r (L.Slots D) := B.affine r
  obtain ⟨C,R,⟨Y⟩⟩ := h X.S V B r hr P (Ready.conditions L B P hr K N)
  exact Y.realize (X := X) (δ := δ) (σ := σ) hr

def Geometries (pairs : FixedPair → Prop) (L : Layout ι W Λ)
    (D : J → Type*) [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] (d : ℕ) :=
  ∀ m : ℕ, 1 < m → ∀ u : J → Fin (m+1), Strict Λ m (net d m u) →
    ∀ K N : ℕ, 3 < K → 2 ≤ N → GeometryInput pairs L D (net d m u) K N

theorem realizations (h : Geometries pairs L D d) :
    L.Realizations (FixedPair.dataOf pairs) D d := by
  intro m hm u hs σ _ K N hk hn _
  exact models (h m hm u hs K N hk hn) σ

theorem normalized {F : Family W} (h : Geometries pairs L D d) (hF : L.Presents F)
    (hd : 0 < d) (hV : ∀ Y, pairs Y → Y.inequality) : PrimeInput D F Λ d :=
  L.normalized hF ((FixedPair.truncated_iff pairs).mpr hV) hd (realizations h)

/-- No assumptions on geometric reductions are needed when there are no
output rows. -/
theorem prime {F : Family W} (h : Nonempty ι → Geometries pairs L D d) (hF : L.Presents F)
    (hd : 0 < d) (hV : ∀ Y, pairs Y → Y.inequality) : PrimeInput D F Λ d := by
  cases isEmpty_or_nonempty ι with
  | inl h₀ =>
    intro α ha _ _ _ _
    exact ⟨1,L.no_rows ha⟩
  | inr h₀ => exact normalized (h h₀) hF hd hV

end BeyondBox.SupportModels
