module

public import BeyondBox.NewDiscriminant.Different
public import BeyondBox.NewDiscriminant.Kummer
public import BeyondBox.NewDiscriminant.Orbits
public import BeyondBox.NewPoints.Actions

/-!
# Inertia orbits and the actual permutation index in a tame chart
-/

@[expose] public section

noncomputable section

open Equiv Equiv.Perm BeyondBox.NewPoints NumberField
open scoped Classical

namespace BeyondBox.NewDiscriminant

namespace Cycles

variable {A J : Type} [Fintype A] [DecidableEq A] (σ : Perm A)

/-- Every orbit has a unique name, either a nontrivial factor or a fixed point. -/
private def name (x : A) : ↥σ.cycleFactorsFinset ⊕ Function.fixedPoints σ :=
  if h : σ x = x then Sum.inr ⟨x,h⟩
  else Sum.inl ⟨σ.cycleOf x,cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_supportFinset_iff.mpr h)⟩

private theorem name_eq (x y : A) : name σ x = name σ y ↔ σ.SameCycle x y := by
  constructor
  · intro h
    by_cases hx : σ x = x
    · by_cases hy : σ y = y
      · rw [name,name,dite_eq_left hx,dite_eq_left hy] at h
        have he : x = y := congrArg Subtype.val (Sum.inr.inj h)
        rw [he]
      rw [name,name,dite_eq_left hx,dite_eq_right hy] at h
      cases h
    by_cases hy : σ y = y
    · rw [name,name,dite_eq_right hx,dite_eq_left hy] at h
      cases h
    rw [name,name,dite_eq_right hx,dite_eq_right hy] at h
    exact (sameCycle_iff_cycleOf_eq_of_mem_supportFinset (mem_supportFinset_iff.mpr hx)
      (mem_supportFinset_iff.mpr hy)).mpr (congrArg Subtype.val (Sum.inl.inj h))
  intro h
  by_cases hx : σ x = x
  · rw [h.eq_of_left hx]
  have hy : σ y ≠ y := mt h.apply_eq_self_iff.mpr hx
  rw [name,name,dite_eq_right hx,dite_eq_right hy]
  exact congrArg Sum.inl (Subtype.ext h.cycleOf_eq)

private theorem name_surj : Function.Surjective (name σ) := by
  rintro (c | x)
  · obtain ⟨a,ha,_⟩ := (mem_cycleFactorsFinset_iff.mp c.property).1
    have he := cycle_is_cycleOf (mem_supportFinset_iff.mpr ha) c.property
    have hn : σ a ≠ a := mem_supportFinset_iff.mp
      (cycleOf_mem_cycleFactorsFinset_iff.mp (by rw [← he]; exact c.property))
    refine ⟨a,?_⟩
    rw [name,dite_eq_right hn]
    exact congrArg Sum.inl (Subtype.ext he.symm)
  refine ⟨x.val,?_⟩
  rw [name,dite_eq_left (show σ x.val = x.val from x.property)]

/-- Counting fibres of an orbit labelling recovers the permutation's
cycle count including every fixed letter. -/
theorem count [Fintype J] (label : A → J) (hs : Function.Surjective label)
    (he : ∀ x y, label x = label y ↔ σ.SameCycle x y) :
    σ.cycleType.card + (Fintype.card A - σ.cycleType.sum) = Fintype.card J := by
  choose a ha using hs
  let f := name σ ∘ a
  have hi : Function.Injective f := by
    intro x y h
    rw [← ha x,← ha y]
    exact (he _ _).mpr ((name_eq σ _ _).mp h)
  have hu : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := name_surj σ y
    exact ⟨label x,(name_eq σ _ _).mpr ((he _ _).mp (ha _))⟩
  rw [Fintype.card_congr (Equiv.ofBijective f ⟨hi,hu⟩),Fintype.card_sum,card_fixedPoints]
  congr 1
  simp [cycleType_def]

end Cycles

namespace Different

variable {A : Type} [Fintype A] [DecidableEq A]
  {K : Type} [Field K] [NumberField K] {p : ℕ}

/-- Local inputs at p. An embedding specializes to a prime over p
and a residue embedding, and these labels have inertia orbits as fibres. -/
structure Labelling (K : Type) [Field K] [NumberField K] (p : ℕ) (σ : Perm A) where
  degree : Fintype.card A = Module.finrank ℚ K
  label : A → Σ q : Above K p, Fin (q.val.inertiaDeg ℤ)
  onto : Function.Surjective label
  orbit : ∀ x y, label x = label y ↔ σ.SameCycle x y
  tame : ∀ q : Above K p, factorization (differentIdeal ℤ (𝓞 K)) q.val =
      q.val.ramificationIdx ℤ - 1

variable [Fact p.Prime]

/-- From the local inertia and different data to the degrees used by the global charge. -/
def Labelling.degrees {σ : Perm A} (D : Labelling K p σ) :
    TameDegrees ((NumberField.discr K).natAbs.factorization p) (permIndex σ) := by
  have h := Cycles.count σ D.label D.onto D.orbit
  simp only [Fintype.card_sigma,Fintype.card_fin] at h
  rw [permIndex_formula,h,D.degree]
  exact Different.tame K p _ rfl D.tame

theorem Labelling.value {σ : Perm A} (D : Labelling K p σ) :
    (NumberField.discr K).natAbs.factorization p = permIndex σ :=
  D.degrees.value

end Different

namespace Kummer

open Polynomial AdjoinRoot

variable {s n m p u : ℕ} {P K : Type} [Field K] {a : K} [Fact p.Prime]
  {G : Subgroup (Perm (Fin n))}

/-- A split local chart for actual residue fields and the subgroup action,
built from the action on a root and local inertia labels. -/
def numberFieldChart [Fact (Irreducible (X ^ m - C a))] (hm : 0 < m) (ha : a ≠ 0)
    (b : Kˣ) (ξ η : rootsOfUnity m K) (sheets : rootsOfUnity m K →* (Fin s → G))
    (hη : autAdjoinRootXPowSubC m a ξ (sectionRoot a b m u) =
      algebraMap K (Radical m a) ((η : Kˣ) : K) * sectionRoot a b m u)
    (R : Residues P n) (x : Fin s → P)
    (D : ∀ j, Different.Labelling (R.K (x j)) p (sheets η j : Perm (Fin n))) :
    RootChart (subgroupIndex G) (sheets ξ) u (fun j => (R.disc (x j)).factorization p) :=
  chart hm ha b ξ η sheets hη _ _ (fun j => (D j).degrees)

end Kummer

end BeyondBox.NewDiscriminant
