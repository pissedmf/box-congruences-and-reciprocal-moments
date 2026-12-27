module

public import BeyondBox.NewPoints.Trace
public import BeyondBox.MovingSupports.Span

/-!
# The span parameter and its height before choosing product powers
-/

@[expose] public section

noncomputable section

open Finset Filter Module BeyondBox.MovingSupports BeyondBox.NewDiscriminant
open scoped Classical

namespace BeyondBox.NewPoints

abbrev Grass (J : Type) (d : ℕ) := {W : Submodule ℚ (J → ℚ) // finrank ℚ W = d}

variable {P Y J Z : Type} [Fintype J] {S : SupportSystem P Y}
  {h : P → ℝ} {X : ℕ → ℝ} {A : ℕ → Finset P} {y : ℕ → Y} {r B : ℕ}

/-- A Veronese presentation for fixed degree and dimension. The support
space is geometric. A proper linear cut has a uniform cover by lower
dimensional supports, even when its rational trace is the entire fibre. -/
structure Veronese (S : SupportSystem P Y) (h : P → ℝ) (B r : ℕ)
    (J Z : Type) [Fintype J] where
  row : P → J → ℚ
  integral : P → J → ℤ
  representative : ∀ x, ∃ c : ℚ, c ≠ 0 ∧ (fun j => (integral x j : ℚ)) = c • row x
  weight : ℝ
  error : ℝ
  nonneg : 0 ≤ weight
  height : ∀ x j, Real.log (max 1 |(integral x j : ℝ)|) ≤ weight * h x + error
  space : Y → Submodule ℚ (J → ℚ)
  contains : ∀ y, S.degree y ≤ B → S.dim y = r → ∀ x ∈ S.points y, row x ∈ space y
  proper : ∃ K, ∀ y, S.degree y ≤ B → S.dim y = r → ∀ W < space y,
    S.Cover y K {x | row x ∈ W}
  parameter : ∀ d : ℕ, d ≤ Fintype.card J → SupportSystem (Grass J d) Z
  regular : ∀ d : ℕ, Set (Grass J d)
  good : ∀ d t y, S.degree y ≤ B → S.dim y = r →
    (t : Grass J d).val = space y → t ∈ regular d
  constructible : ∀ d hd z, (parameter d hd).Constructible z (regular d)
  pluecker : Submodule ℚ (J → ℚ) → ℝ
  read : ∀ (k : ℕ) (x : Fin k → P),
    LinearIndependent ℚ (fun i j => (integral (x i) j : ℚ)) →
    ∃ cols : Fin k → J,
      pluecker (Submodule.span ℚ (Set.range (fun i j => (integral (x i) j : ℚ)))) ≤
        Real.log (max 1 |((Matrix.of fun i j => integral (x i) (cols j)).det : ℝ)|)
  project : Z → Submodule ℚ (J → ℚ) → ℝ
  shift : Z → ℝ
  projection : ∀ z W, project z W ≤ pluecker W + shift z
  ambient : P → ℝ
  a : ℝ
  b : ℝ
  pos : 0 ≤ a
  embedding : ∀ x, ambient x ≤ a * h x + b

namespace Veronese

variable (V : Veronese S h B r J Z)

theorem span (e : Prepared S X A y h r)
    (hs : ∀ i, S.degree (y i) ≤ B ∧ S.dim (y i) = r) :
    ∀ᶠ i in atTop, sampleSpace V.row (A i) = V.space (y i) := by
  obtain ⟨K,hK⟩ := V.proper
  filter_upwards [e.escape K 1 one_pos] with i hi
  have sub (x) (hx : x ∈ A i) := V.contains _ (hs i).1 (hs i).2 x (e.belongs i x hx)
  have hle : sampleSpace V.row (A i) ≤ V.space (y i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact sub x hx
  by_contra hn
  have impossible (U : Set P) (hc : S.Cover (y i) K U) (ha : ∀ x ∈ A i, x ∈ U) : False := by
    have he := hi U hc
    rw [filter_true_of_mem ha,one_mul] at he
    exact he.false
  exact impossible _ (hK _ (hs i).1 (hs i).2 _ (lt_of_le_of_ne hle hn))
    fun x hx => Submodule.subset_span ⟨x,hx,rfl⟩

theorem coordinate_bound (e : Prepared S X A y h r) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ i in atTop, ∀ x ∈ A i, ∀ j,
      |(V.integral x j : ℝ)| ≤ X i ^ L := by
  obtain ⟨C,hC,hA⟩ := e.height
  have hw := V.nonneg
  refine ⟨V.weight*C + |V.error|,by positivity,?_⟩
  filter_upwards [hA,(Real.tendsto_log_atTop.comp e.tends).eventually_ge_atTop 1]
    with i hi hlog x hx j
  have hx' : 0 < X i := by linarith [e.large i]
  rw [Real.rpow_def_of_pos hx']
  apply (le_max_right (1:ℝ) _).trans
  apply (Real.log_le_iff_le_exp (one_pos.trans_le (le_max_left _ _))).mp
  refine (V.height x j).trans ?_
  have ht := mul_le_mul_of_nonneg_left (hi x hx) hw
  have he := (le_abs_self V.error).trans
    (le_mul_of_one_le_right (abs_nonneg _) (show 1 ≤ Real.log (X i) from hlog))
  linarith only [ht,he]

theorem height_bound (e : Prepared S X A y h r) {d : ℕ} {u : ℕ → ℕ}
    (hu : StrictMono u) (t : ℕ → Grass J d)
    (ht : ∀ i, (t i).val = sampleSpace V.row (A (u i))) :
    ∃ C : ℝ, ∃ D : ℝ, ∀ᶠ i in atTop, V.pluecker (t i).val ≤ C * Real.log (X (u i)) + D := by
  obtain ⟨L,hL,h⟩ := V.coordinate_bound e
  refine ⟨d*L,Real.log (Fintype.card (Equiv.Perm (Fin d))),?_⟩
  filter_upwards [hu.tendsto_atTop.eventually h] with i hi
  obtain ⟨x,_,hl,hs,hb⟩ := basis_minors (v := V.row) (T := A (u i))
    V.integral (one_le_two.trans (e.large _)) hL (fun x _ => V.representative x) hi
  obtain ⟨cols,hc⟩ := V.read _ x hl
  have he := hc.trans (hb cols)
  rw [hs,← ht i,(t i).property] at he
  exact he.trans_eq (by ring)

end Veronese

/-- A single dense parameter sequence on a fixed open with bounded
complement and a projection into the projective parameter space. -/
structure Path (V : Veronese S h B r J Z) (X : ℕ → ℝ) (A : ℕ → Finset P)
    (y : ℕ → Y) (d : ℕ) (hd : d ≤ Fintype.card J) where
  t : ℕ → Grass J d
  z : Z
  span : ∀ i, (t i).val = sampleSpace V.row (A i)
  identified : ∀ᶠ i in atTop, (t i).val = V.space (y i)
  dense : (V.parameter d hd).DenseSequence t z
  openSet : ∃ K W, (V.parameter d hd).Cover z K W ∧
    (∀ t ∈ (V.parameter d hd).points z, t ∉ W → t ∈ V.regular d) ∧
    ∀ᶠ i in atTop, t i ∉ W
  slope : ℝ
  constant : ℝ
  bound : ∀ᶠ i in atTop, V.pluecker (t i).val ≤ slope * Real.log (X i) + constant

/-- Construct a height scale before providing any models for the
products. Its parameter coefficient is exactly the one from the minors. -/
def Path.scale {V : Veronese S h B r J Z} {d : ℕ} {hd : d ≤ Fintype.card J}
    (p : Path V X A y d hd) : Scale X h p.slope where
  parameter i := V.project p.z (p.t i).val
  paramError := p.constant + V.shift p.z
  parameterBound := by
    filter_upwards [p.bound] with i hi
    exact (V.projection p.z _).trans ((add_le_add hi le_rfl).trans_eq (add_assoc ..))
  grassmann i := V.pluecker (p.t i).val
  slope := p.slope
  constant := p.constant
  grassmannBound := p.bound
  ambient := V.ambient
  q := V.a
  nonneg := V.pos
  error := V.b
  embedding := V.embedding

theorem Veronese.select (V : Veronese S h B r J Z) (e : Prepared S X A y h r)
    (hs : ∀ i, S.degree (y i) ≤ B ∧ S.dim (y i) = r) :
    ∃ (u : ℕ → ℕ) (d : ℕ) (hd : d ≤ Fintype.card J),
      StrictMono u ∧ Nonempty (Path V (X ∘ u) (A ∘ u) (y ∘ u) d hd) := by
  obtain ⟨d,hd,u,z,t,hu,ht,hdense⟩ := one_family V.parameter V.row A
  have he : ∀ᶠ i in atTop, (t i).val = V.space (y (u i)) := by
    filter_upwards [hu.tendsto_atTop.eventually (V.span e hs)] with i hi
    exact (ht i).trans hi
  have hg : ∀ᶠ i in atTop, t i ∈ V.regular d :=
    he.mono fun i hi => V.good d _ _ (hs (u i)).1 (hs (u i)).2 hi
  have hop := hdense.shrink (V.constructible d hd z) hg.frequently
  obtain ⟨C,D,h⟩ := V.height_bound e hu t ht
  exact ⟨u,d,hd,hu,⟨⟨t,z,ht,he,hdense,hop,C,D,h⟩⟩⟩

end BeyondBox.NewPoints
