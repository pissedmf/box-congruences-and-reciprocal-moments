module

public import BeyondBox.NewPoints.Selection
public import BeyondBox.NewDiscriminant.Product
public import BeyondBox.MovingSupports.Interface

/-!
# From generic open subsets to samples in a single affine family
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.MovingSupports BeyondBox.NewDiscriminant
open scoped Classical

namespace BeyondBox.NewPoints

variable {P Y Q : Type} {S : SupportSystem P Y} {h : P → ℝ}
  {disc : P → ℕ} {ok : Finset P → Prop} {X : ℕ → ℝ} {A : ℕ → Finset P}
  {y : ℕ → Y} {r N s : ℕ} {α γ : ℝ}

/-- Restrict a sequence to a subsequence and a fibrewise dense open. -/
def restrictTo (A : ℕ → Finset P) (u : ℕ → ℕ) (bad : ℕ → Set P) (i : ℕ) :=
  (A (u i)).filter (· ∉ bad i)

/-- Every proper bounded cut has negligible mass. A principal smooth open
therefore retains the right exponent as well as both escape properties. -/
theorem Sample.shrink (e : Sample S disc h ok X A y r α γ) (hd : S.Decomposition)
    (hok : ∀ {B T : Finset P}, ok B → T ⊆ B → ok T)
    {u : ℕ → ℕ} (hu : StrictMono u) (bad : ℕ → Set P)
    {K : ℕ} (hbad : ∀ᶠ i in atTop, S.Cover (y (u i)) K (bad i)) :
    Sample S disc h ok (X ∘ u) (restrictTo A u bad) (y ∘ u) r α γ := by
  let T := restrictTo A u bad
  have hs (i : ℕ) : T i ⊆ A (u i) := filter_subset _ _
  have hg := e.geometric.subsequence hu
  have half : ∀ᶠ i in atTop, ((A (u i)).card : ℝ) ≤ 2 * (T i).card := by
    filter_upwards [hg K (1/2) (by norm_num),hbad] with i hi hb
    have ht := hi _ hb
    have htotal : (((A (u i)).filter (· ∈ bad i)).card : ℝ) + (T i).card =
        (A (u i)).card := by
      exact_mod_cast card_filter_add_card_filter_not (s := A (u i)) (· ∈ bad i)
    simp only [Function.comp_apply] at ht
    linarith
  have he : S.GeometricEscape T (y ∘ u) := hg.retain (by
    filter_upwards [half] with i hi
    exact ⟨hs i, by exact_mod_cast hi⟩)
  obtain ⟨B,hB⟩ := e.support
  refine ⟨e.pos,e.exponent,e.tends.comp hu.tendsto_atTop,fun i => e.large (u i),
    ⟨B,fun i => hB (u i)⟩,fun i => hok (e.valid _) (hs i),
    fun i x hx => e.bound _ x (hs i hx),fun i x hx => e.retained _ x (hs i hx),?_,
    he.escapes hd (fun i => (hB (u i)).2),he⟩
  obtain ⟨c,hc,hm⟩ := e.many
  refine ⟨c/2, by positivity, ?_⟩
  filter_upwards [half,hu.tendsto_atTop.eventually hm] with i hi hi'
  change c/2 * X (u i)^γ ≤ ((T i).card : ℝ)
  linarith

/-- Bézout and descent give uniform covers of the proper zero loci
of bounded-degree tests in the affine chart. -/
def ChartCuts (S : SupportSystem P Y) (y : ℕ → Y) (F : Family P N) : Prop :=
  ∀ D, ∃ B, ∀ᶠ i in atTop, ∀ f, F.degree D f →
    (∃ x ∈ F.fibre i, f x ≠ 0) → S.Cover (y i) B {x | f x = 0}

theorem Sample.tests (e : Sample S disc h ok X A y r α γ) {F : Family P N}
    (hc : ChartCuts S y F) : PolynomialEscape A F.fibre F.degree := by
  intro D ε hε
  obtain ⟨B,hB⟩ := hc D
  filter_upwards [e.geometric B ε hε,hB] with i hi hb f hf hn
  exact hi _ (hb f hf hn)

/-- An equation for the exceptional complement of an open on the product.
Geometric points need not be rational. The open is detected by one good
geometric tuple at integral coefficients, with uniform covers of the bad
coordinate slices. The coefficient degree is controlled independently of
the heights of these initial coefficients. -/
def GeometricOpen (S : SupportSystem P Y) (y : ℕ → Y) (F : Family P N)
    (incl : P → Q) (l : Filter (Input P s N)) : Prop :=
  ∀ U ∈ l, ∃ D K : ℕ, ∀ᶠ i in atTop,
    ∃ (Φ : (Fin s → P) → (Fin (N+1) → ℕ) → ℚ)
      (w : Fin (N+1) → ℕ) (good : (Fin s → Q) → Prop),
      (∀ x j v, F.degree D (fun z => Φ (Function.update x j z) v)) ∧
      (∀ x, ∃ f : MvPolynomial (Fin (N+1)) ℚ, f.totalDegree ≤ D ∧
        ∀ v, Φ x v = MvPolynomial.eval (fun j => (v j : ℚ)) f) ∧
      (∃ z, good z) ∧
      (∀ z j, good z → S.Cover (y i) K {x | ¬good (Function.update z j (incl x))}) ∧
      (∀ x, good (incl ∘ x) → Φ x w ≠ 0) ∧
      ∀ x v, (∀ j, x j ∈ F.fibre i) → v ≠ 0 → Φ x v ≠ 0 → Input.mk i x v ∈ U

theorem Sample.separates (e : Sample S disc h ok X A y r α γ) {F : Family P N}
    (hs : ∀ i, ∀ x ∈ A i, x ∈ F.fibre i) {incl : P → Q} {l : Filter (Input P s N)}
    (ho : GeometricOpen S y F incl l) : F.Separates l := by
  intro U hU
  obtain ⟨D,K,hD⟩ := ho U hU
  refine ⟨D,?_⟩
  filter_upwards [hD, e.trace_nonempty (ι := Fin s) K incl] with i hi ht
  obtain ⟨Φ,w,good,hsite,hw,hg,hcut,hn,hop⟩ := hi
  obtain ⟨x,hx,hx'⟩ := ht good hg hcut
  exact ⟨Φ,hsite,hw,⟨x,w,fun j => hs i _ (hx j),hn x hx'⟩,hop⟩

open BoxMoments.Geometry

variable {G : Type} [Group G] {pairs : FixedPair → Prop} {ind : G → ℕ}
  {d n : ℕ} {C₁ : ℝ}

/-- A product presentation before the rational nonvanishing step.
The separating equation is only assumed nonzero geometrically. -/
structure Presented (pairs : FixedPair → Prop) (ind : G → ℕ)
    (S : SupportSystem P Y) (y : ℕ → Y) (incl : P → Q)
    (F : Family P N) (H : Scale X h C₁) (disc : P → ℕ) (s r n d : ℕ) where
  generic : Filter (Input P s N)
  open_set : GeometricOpen S y F incl generic
  O : Boundary (Input P s N) generic H.segre
  resolve : ∀ T f, Contact.Route O.labels T f →
    ∃ R : Model pairs ind (fun q j => disc (q.site j)) O T f,
      ∃ E : F.Blowup R.base, Nonempty (Cover s n (s*r) (s-1) d N
        (fun z => R.Y.hKD (R.lift z)) R.correction.effective.height E.E.effective.height
        (fun z => H.parameter (R.base z).k) (fun z => dualHeight (R.base z).w)
        (fun z j => h ((R.base z).site j)))

/-- One family of supports in an affine chart, with constant parameter
height slope and independently resolved product powers. -/
structure Presentation (pairs : FixedPair → Prop) (ind : G → ℕ)
    (S : SupportSystem P Y) (X : ℕ → ℝ) (A : ℕ → Finset P) (y : ℕ → Y)
    (h : P → ℝ) (disc : P → ℕ) (r n d N : ℕ) (C₁ : ℝ) where
  geometric : Type
  incl : P → geometric
  F : Family P N
  H : Scale X h C₁
  onFibre : ∀ i, ∀ x ∈ A i, x ∈ F.fibre i
  cuts : ChartCuts S y F
  models : ∀ s, 2 ≤ s → Nonempty (Presented pairs ind S y incl F H disc s r n d)

def Presentation.realize (p : Presentation pairs ind S X A y h disc r n d N C₁)
    (e : Sample S disc h ok X A y r α γ) :
    Moving pairs ind n r X A h disc d N C₁ where
  F := p.F
  H := p.H
  onFibre := p.onFibre
  models s hs := by
    obtain ⟨m⟩ := p.models s hs
    exact ⟨⟨m.generic,e.separates p.onFibre m.open_set,m.O,m.resolve⟩⟩

/-- A sequence has the required numerical height bound on one
unbounded sample, with no product or prime selected yet. -/
structure Prepared (S : SupportSystem P Y) (X : ℕ → ℝ) (A : ℕ → Finset P)
    (y : ℕ → Y) (h : P → ℝ) (r : ℕ) : Prop where
  positive : 0 < r
  tends : Tendsto X atTop atTop
  large : ∀ i, 2 ≤ X i
  support : ∃ B, ∀ i, S.dim (y i) = r ∧ S.degree (y i) ≤ B
  belongs : ∀ i, ∀ x ∈ A i, x ∈ S.points (y i)
  height : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ x ∈ A i, h x ≤ C * Real.log (X i)
  escape : S.GeometricEscape A y

theorem Sample.prepare (e : Sample S disc h ok X A y r α γ)
    (hd : ∀ x, 0 < disc x) (hc : HeightCutoff disc h) : Prepared S X A y h r :=
  ⟨e.pos,e.tends,e.large,e.support,fun i x hx => (e.retained i x hx).1,
    e.log_height hd hc,e.geometric⟩

end BeyondBox.NewPoints
