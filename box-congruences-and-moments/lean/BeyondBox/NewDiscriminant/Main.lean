module

public import BeyondBox.NewDiscriminant.Single
public import BeyondBox.NewDiscriminant.Product
public import BeyondBox.NewDiscriminant.Orbits
public import BeyondBox.NewDiscriminant.Kummer
public import BeyondBox.NewDiscriminant.Normalization
public import BeyondBox.NewDiscriminant.Cycles
public import BeyondBox.NewDiscriminant.Descent
public import BoxMoments.Vojta.Specialization

/-!
# D02 discriminant comparisons from the rational fixed-pair inequality
-/

@[expose] public section

noncomputable section

open Filter BoxMoments BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.NewDiscriminant


/-- The rest of this development uses only the rational fixed-pair form.
This specialization is optional when that is supplied directly. -/
theorem rational (v : OAI.NumberTheory.Vojta.TruncatedHeightInequality) :
    Truncated (FixedPair.dataOf Vojta.compatible) :=
  (FixedPair.truncated_iff _).mpr (Vojta.fixed_pairs v)

/-- The tuple comparison with all choices in their required order. Model
and exceptional open are uniform over specialisations of the fields. -/
theorem discriminant_comparison {Ω G : Type} [Group G] [Fintype G] {s : ℕ}
    {l : Filter Ω} {h : Ω → ℝ} {pairs : FixedPair → Prop}
    {ind : G → ℕ} {d : Ω → Fin s → ℕ} {b ρ : ℝ}
    (O : Boundary Ω l h)
    (resolve : ∀ T f, Contact.Route O.labels T f → Nonempty (Model pairs ind d O T f))
    (V : Truncated (FixedPair.dataOf pairs)) (hb : IndexBound ind b) (hρ : 0 < ρ) :
    ∃ T f, Contact.Route O.labels T f ∧ ∃ R : Model pairs ind d O T f,
      ∃ C : ℝ, ∀ᶠ x in l, ∃ z : R.U, R.base z = x ∧
        ((∀ j, 0 < d x j) → R.canonical z ≤
          b * (∑ j, Real.log (d x j)) + ρ * h x + C) := by
  obtain ⟨M,T,f,hM,hm,route,sep⟩ := O.prepare hρ
  obtain ⟨R⟩ := resolve T f route
  obtain ⟨C,hC⟩ := R.compare V hb hρ hM hm sep none
  refine ⟨T,f,route,R,C,?_⟩
  filter_upwards [hC] with x hx
  obtain ⟨z,hz,hu⟩ := hx
  exact ⟨z,hz,fun hd => hu ⟨hd,by simp⟩⟩

namespace Residues

variable {P Ω G : Type} [Group G] [Fintype G] {s n : ℕ} {l : Filter Ω}
    {pairs : FixedPair → Prop} {ind : G → ℕ} {b ρ : ℝ} (D : Residues P n)

/-- The inequality for actual absolute number-field discriminants. With a
distinguished index only the tuples of isomorphic residue fields are tested.
Without such an index every tuple is tested. -/
theorem comparison {h : Ω → ℝ} (site : Ω → Fin s → P) (i : Option (Fin s))
    (O : Boundary Ω l h)
    (resolve : ∀ T f, Contact.Route O.labels T f →
      Nonempty (Model pairs ind (fun x j => D.disc (site x j)) O T f))
    (V : Truncated (FixedPair.dataOf pairs)) (hb : IndexBound ind b) (hρ : 0 < ρ) :
    ∃ T f, Contact.Route O.labels T f ∧
      ∃ R : Model pairs ind (fun x j => D.disc (site x j)) O T f,
      ∃ C : ℝ, ∀ᶠ x in l, ∃ z : R.U, R.base z = x ∧
        ((∀ t, i = some t → ∀ j, Nonempty (D.K (site x j) ≃+* D.K (site x t))) →
          R.canonical z ≤
            charge i b (fun j => Real.log |(NumberField.discr (D.K (site x j)) : ℝ)|) +
            ρ * h x + C) := by
  obtain ⟨M,T,f,hM,hm,route,sep⟩ := O.prepare hρ
  obtain ⟨R⟩ := resolve T f route
  obtain ⟨C,hC⟩ := R.compare V hb hρ hM hm sep i
  refine ⟨T,f,route,R,C,?_⟩
  filter_upwards [hC] with x hx
  obtain ⟨z,hz,hu⟩ := hx
  refine ⟨z,hz,fun hiso => ?_⟩
  simp_rw [← D.logarithm]
  refine hu ⟨fun _ => D.positive _,?_⟩
  intro t ht j
  obtain ⟨e⟩ := hiso t ht j
  exact D.equal e

/-- The fixed-support cutoff directly in terms of Mathlib field discriminants. -/
theorem height {h : P → ℝ} (S : Strata P)
    (models : ∀ y, 0 < S.dimension y → S.integral y →
      Nonempty (Single pairs ind n (S.dimension y) D.disc h (S.generic y)))
    (V : Truncated (FixedPair.dataOf pairs)) (hb : IndexBound ind b) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x,
      h x ≤ C * (1 + Real.log |(NumberField.discr (D.K x) : ℝ)|) := by
  obtain ⟨C,hC,hcut⟩ := cutoff S models V hb hn D.positive
  exact ⟨C,hC,fun x => by rw [← D.logarithm]; exact hcut x⟩

end Residues

/-- Descended heights and bounded Galois variation give the conjugate
coordinate data on a normal lift. Each site may have its own ordering. -/
def Fibres.heights {U Ω P L : Type} {n s : ℕ} [Field L] [Algebra ℚ L] [IsAlgClosed L]
    [Normal ℚ L] {R : Residues P n} (F : Fibres R L Ω) (site : U → Fin s → P)
    (order : U → Fin s → Equiv.Perm (Fin n)) (h : U → Fin s → ℝ) (c : Ω → ℝ)
    (B E : ℝ) (hB : ∀ σ x, |c x - c (F.conjugate σ x)| ≤ B)
    (hE : ∀ z i, |h z i - ∑ j, c (F.point (site z i)
      (R.labels L (site z i) (order z i j)))| ≤ E) :
    Conjugates s n h (fun a z => c (F.point (site z a.1)
      (R.labels L (site z a.1) (order z a.1 a.2)))) where
  descentError := E
  orbitError := B
  descent := hE
  orbit z i j j' := by
    obtain ⟨σ,hσ⟩ := R.transitive (L := L) (site z i) (order z i j) (order z i j')
    have hh := hB σ (F.point (site z i) (R.labels L (site z i) (order z i j)))
    rw [F.equivariant,← R.act_labels,hσ] at hh
    exact hh

namespace OrderingQuotient

open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {P Ω L : Type} {n : ℕ} [Field L] [Algebra ℚ L]
  {R : Residues P n} {F : Fibres R L Ω} {G : Subgroup (Equiv.Perm (Fin n))} {W : Scheme.{0}}
  (Q : OrderingQuotient F G W)

/-- All rational quotient points representing one closed point,
including every choice of a permitted ordering. -/
abbrev Locus := {q : rationalBase ⟶ W // ∃ x, Q.Represents x q}

def points : Q.Locus ↪ (rationalBase ⟶ W) := ⟨Subtype.val,Subtype.val_injective⟩

def origin (q : Q.Locus) : P := q.property.choose

theorem origin_spec (q : Q.Locus) : Q.Represents (Q.origin q) (Q.points q) :=
  q.property.choose_spec

/-- A choice of rational representatives is an injection. -/
theorem select [IsAlgClosed L] [IsGalois ℚ L] (hn : 0 < n) :
    ∃ t : {x // R.Admitted L G x} ↪ Q.Locus, ∀ x, Q.origin (t x) = x.val := by
  obtain ⟨q,hq⟩ := Q.injection hn
  let t (x : {x // R.Admitted L G x}) : Q.Locus := ⟨q x,x.val,hq x⟩
  exact ⟨⟨t,fun _ _ h => q.injective (congrArg Subtype.val h)⟩,
    fun x => Q.unique hn (Q.origin_spec (t x)) (hq x)⟩

variable {pairs : FixedPair → Prop} {ind : G → ℕ}
  {h : (rationalBase ⟶ W) → ℝ} {b : ℝ}

/-- This cutoff is uniform over the orderings, and charges the absolute
discriminant of the actual residue field. -/
theorem height (S : Strata Q.Locus)
    (models : ∀ y, 0 < S.dimension y → S.integral y →
      Nonempty (Single pairs ind n (S.dimension y) (R.disc ∘ Q.origin) (h ∘ Q.points) (S.generic y)))
    (V : Truncated (FixedPair.dataOf pairs))
    (hb : IndexBound ind b) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x q, Q.Represents x q →
      h q ≤ C * (1 + Real.log |(NumberField.discr (R.K x) : ℝ)|) := by
  obtain ⟨C,hC,hcut⟩ := cutoff S models V hb hn (fun _ => R.positive _)
  refine ⟨C,hC,fun x q hx => ?_⟩
  let y : Q.Locus := ⟨q,x,hx⟩
  have h' : h q ≤ C * (1 + Real.log (R.disc (Q.origin y))) := hcut y
  rw [Q.unique hn (Q.origin_spec y) hx,R.logarithm] at h'
  exact h'

end OrderingQuotient

/-- Exact order of the specialized inertia in the product torsor. -/
theorem specialized_order {s : ℕ} {G : Type} [Group G]
    (σ : Fin s → G) {u : ℕ} (hu : 0 < u) :
    orderOf (σ ^ u) = orderOf σ / Nat.gcd (orderOf σ) u ∧
    orderOf (σ ^ u) = Finset.univ.lcm (fun j => orderOf (σ j ^ u)) := by
  refine ⟨orderOf_pow' _ hu.ne',?_⟩
  simpa only [Pi.pow_apply] using Pi.orderOf (σ ^ u)

end BeyondBox.NewDiscriminant
