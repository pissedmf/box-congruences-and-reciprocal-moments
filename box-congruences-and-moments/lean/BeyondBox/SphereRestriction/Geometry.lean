module

public import BeyondBox.SphereRestriction.Divisor
public import BeyondBox.SphereRestriction.PolynomialGap
public import BeyondBox.SphereRestriction.NormalForm
public import BeyondBox.SphereRestriction.Regular

/-!
# Fixed geometric inputs for polynomial measurements
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

open SphereBands BoxMoments.Geometry

variable {b t : ℕ} {R L U C : ℝ}

theorem representative_morse {T : Set (Coeff b)}
    (hm : ∀ c ∈ T, Morse c) {w : Parameters 1 (coeffDim b)}
    (hw : Admissible (single T) w L U) : Morse (representative w) := by
  obtain ⟨s, hs, ht⟩ := hw.domain
  have he : representative w = s • scaled w s 0 := by
    funext i
    exact (mul_div_cancel₀ _ hs.ne').symm
  have h : Morse (scaled w s 0 : Coeff b) := hm _ ht
  rw [he]
  exact h.smul hs.ne'

/-- A lift represented by the actual polynomial metric on a tuple. -/
structure MorseLift (Y : FixedPair) (I : Inverse 3 1 (coeffDim b) t)
    (C R : ℝ) (X : Fin t → Fin 3 → ℤ) (w : Parameters 1 (coeffDim b)) (q : Fin t) where
  y : InteriorPoint Y.π Y.D
  hF : ℝ
  metrics : MorseMetrics b t (polynomialGap R X w q) hF C
  ample : |Y.hA y - I.height X w| ≤ C
  canonical : |Y.hKD y - (hF + (canonicalDegree 3 t : ℝ) * tupleHeight X -
    coeffDim b * normalHeight w)| ≤ C

def MorseLift.normalized {Y : FixedPair} {I : Inverse 3 1 (coeffDim b) t}
    {X : Fin t → Fin 3 → ℤ} {w : Parameters 1 (coeffDim b)} {q : Fin t} {T : Set (Coeff b)}
    (P : MorseLift Y I C R X w q) (hb : 1 ≤ b) (hR : 0 < R)
    (hw : Admissible (single T) w L U) (hne : ∃ p, rawValue w (X p) ≠ rawValue w (X q)) :
    Lift Y (monomialMap b) I C R X w := by
  have hg := polynomialGap_pos hR hw hne
  have hdet : Nonempty (Gap (monomialMap b) R X w (polynomialGap R X w q)) := by
    rw [← projectedGap_polynomial hb hR] at hg ⊢
    exact detected hR hw hg
  exact ⟨P.y, P.hF, _, Classical.choice hdet, P.metrics.normalized, P.ample, P.canonical⟩

/-- The chart input for the geometric construction is uniform over all
real representatives of the chosen compact family, including nonsampled
coefficient classes. -/
def AnalyticCharts (T : Set (Coeff b)) : Prop :=
  ∀ c ∈ T, ∀ r : ℝ, r ≠ 0 →
    (∀ x : UnitSite, sphereGradient (r • c) x ≠ 0 → RegularChart (r • c) x) ∧
    (∀ x : UnitSite, sphereGradient (r • c) x = 0 → ProductChart (r • c) x)

theorem charts_of_morse {T : Set (Coeff b)} (hm : ∀ c ∈ T, Morse c) :
    AnalyticCharts T := by
  intro c hc r hr
  exact ⟨fun x hx => regular_chart x hx, ((hm c hc).smul hr).normal_form⟩

/-- External geometric realization on a principal open away from the
incidence locus. -/
structure MorseResolution (t : ℕ) (T : Set (Coeff b)) where
  Y : FixedPair
  empty : Y.D = ∅
  contacts : ∀ x, Y.contacts x = ∅
  compatible : AmplePresentation Y
  inverse : Inverse 3 1 (coeffDim b) t
  C : ℝ
  chart : ProductForm 3 1 (coeffDim b) t
  q : Fin t
  graph : (Fin t → Fin 3 → ℤ) → Parameters 1 (coeffDim b) → InteriorPoint Y.π Y.D → Prop
  lift : ∀ (R L U : ℝ) (X : Fin t → Fin 3 → ℤ) (w : Parameters 1 (coeffDim b)),
    1 ≤ R → Common R X → Admissible (single T) w L U → chart.value X w ≠ 0 →
    (∃ p, rawValue w (X p) ≠ rawValue w (X q)) →
    ∃ P : MorseLift Y inverse C R X w q, graph X w P.y
  pullback : ∀ Z : Set Y.X, IsClosed Z → Z ≠ Set.univ →
    ∃ F : ProductForm 3 1 (coeffDim b) t, ∀ X w y, graph X w y → Y.point y ∈ Z →
      F.value X w = 0

def MorseResolution.normalized {T : Set (Coeff b)} (A : MorseResolution t T)
    (hb : 1 ≤ b) (ht : 3 ≤ t) :
    Resolution t (monomialMap b) (single T) := by
  have hp := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card (Fin t) by rw [Fintype.card_fin]; omega) A.q
  let p := Classical.choose hp
  have hp' : p ≠ A.q := Classical.choose_spec hp
  refine {
    Y := A.Y, empty := A.empty, contacts := A.contacts, compatible := A.compatible
    inverse := A.inverse, C := A.C, chart := A.chart.product (pairSection hb p A.q hp')
    graph := A.graph, pullback := A.pullback, lift := ?_ }
  intro R L U X w hR hX hw hn
  rw [ProductForm.product_value, pairSection_value, mul_ne_zero_iff] at hn
  have hne : ∃ i, rawValue w (X i) ≠ rawValue w (X A.q) := by
    refine ⟨p, fun he => hn.2 ?_⟩
    rw [he, sub_self, Complex.ofReal_zero]
  obtain ⟨P, hg⟩ := A.lift R L U X w hR hX hw hn.1 hne
  exact ⟨P.normalized hb (zero_lt_one.trans_le hR) hw hne, hg⟩

/-- The geometric construction is required only for fixed compact families
inside the real Morse locus. -/
def MorseResolutions (b : ℕ) : Prop :=
  ∀ T : Set (Coeff b), IsCompact T → (0 : Coeff b) ∉ T → AnalyticCharts T →
    ∀ t : ℕ, 3 ≤ t → Nonempty (MorseResolution t T)

theorem MorseResolutions.normalized (geom : MorseResolutions b) (hb : 1 ≤ b)
    {T : Set (Coeff b)} (ht : IsCompact T) (hm : ∀ c ∈ T, Morse c) :
    ResolutionFamily (monomialMap b) (single T) := by
  intro t ht'
  have hn : (0 : Coeff b) ∉ T := fun h => zero_not_morse b (hm _ h)
  obtain ⟨A⟩ := geom T ht hn (charts_of_morse hm) t ht'
  exact ⟨A.normalized hb ht'⟩

end BeyondBox.SphereRestriction
