module

public import BeyondBox.RankSlack.Ordinary

/-!
# From labelled real and residue cells to a primitive grid
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RankSlack

open BeyondBox.GranvilleCount BeyondBox.TwistParameters

/-- A family of real regions and admissible residues. The elementary
conditions concern individual pairs and a single unrestricted translate. -/
structure Cells {V ι : Type*} (I : Finset ι) (B : Finset V) (part : V → ℕ)
    (f : ℕ → V → Prop) (g : ℕ → ℕ → ℝ) (e : ℕ × ℕ) (Y P C : ℝ) (q : ℕ) where
  vec : V → Plane.Pair
  inj : Function.Injective vec
  owner : V → ι
  D : ι → Finset Plane.Pair
  r : ι → Residue q
  area : ι → ℝ
  mass : ι → ℕ → ℝ
  lattice : ∀ i ∈ I, PlaneLattice (D i) (Y * area i) P C
  bounded : ∀ i ∈ I, |Y * area i| ≤ C * P^2
  box : ∀ i ∈ I, ∀ x ∈ D i, x ≠ 0 ∧ (x.1.natAbs:ℝ) ≤ P ∧ (x.2.natAbs:ℝ) ≤ P
  unit : ∀ i ∈ I, ∀ x, reduce q x = r i → (content x).Coprime q
  forward : ∀ v ∈ Plane.passing B part f e, owner v ∈ I ∧ vec v ∈ D (owner v) ∧
    reduce q (vec v) = r (owner v) ∧ content (vec v) = 1
  backward : ∀ i ∈ I, ∀ x ∈ D i, reduce q x = r i → content x = 1 →
    ∃ v ∈ Plane.passing B part f e, owner v = i ∧ vec v = x
  residue : ∀ i ∈ I, HasSum (mass i) (Plane.residueMass q)
  integral : ∀ t, (if e.1*e.2 ∣ t then g e.1 t else 0) = ∑ i ∈ I, area i * mass i t

namespace Cells

variable {V ι : Type*} {I : Finset ι} {B : Finset V} {part : V → ℕ} {f : ℕ → V → Prop}
    {g : ℕ → ℕ → ℝ} {e : ℕ × ℕ} {Y P C : ℝ} {q : ℕ}
    (G : Cells I B part f g e Y P C q)

def points (i : ι) := (G.D i).filter fun x => reduce q x = G.r i

private def bijection {a : ι → ℕ} (ha : Function.Injective a) (i : ι) (hi : i ∈ I) :
    ↥((Plane.passing B part f e).filter fun v => a (G.owner v) = a i) ≃
      ↥(Plane.primitive (G.points i)) := by
  let S := (Plane.passing B part f e).filter fun v => a (G.owner v) = a i
  have hs (v : ↥S) : G.vec v ∈ Plane.primitive (G.points i) := by
    obtain ⟨hv,he⟩ := mem_filter.mp v.property
    obtain ⟨_,hd,hr,hc⟩ := G.forward v hv
    rw [ha he] at hd hr
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hd,hr⟩,hc⟩
  refine Equiv.ofBijective (fun v : ↥S => (⟨G.vec v,hs v⟩ : ↥(Plane.primitive (G.points i))))
    ⟨fun u v h => Subtype.ext (G.inj (congrArg Subtype.val h)), ?_⟩
  intro w
  obtain ⟨hw,hc⟩ := mem_filter.mp w.property
  obtain ⟨hd,hr⟩ := mem_filter.mp hw
  obtain ⟨v,hv,he,hx⟩ := G.backward i hi w hd hr hc
  exact ⟨⟨v,mem_filter.mpr ⟨hv,congrArg a he⟩⟩,Subtype.ext hx⟩

include G in
theorem grid [Countable ι] [Nonempty ι] [NeZero q] :
    ∃ g' : Plane.Grid B part f g e Y P C, g'.cells.card = I.card := by
  obtain ⟨a,ha⟩ := exists_injective_nat ι
  let d := Function.invFun a
  have he (i : ι) : d (a i) = i := Function.leftInverse_invFun ha i
  refine ⟨{
    q := q
    cells := I.image a
    points := fun n => G.points (d n)
    area := fun n => G.area (d n)
    m := fun n => G.mass (d n)
    owner := fun v => a (G.owner v)
    ordinary := ?_
    maps := fun v hv => mem_image_of_mem a (G.forward _ hv).1
    correspondence := ?_
    mass := ?_
    integral := ?_
  },card_image_of_injective I ha⟩
  · intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    rw [he]
    exact ordinary (G.lattice i hi) (G.bounded i hi) (G.box i hi) (G.unit i hi)
  · intro n hn
    apply Classical.choice
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    rw [he]
    exact ⟨G.bijection ha i hi⟩
  · intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    rw [he]
    exact G.residue i hi
  · intro t
    rw [G.integral,sum_image ha.injOn]
    simp only [he]

end Cells

end BeyondBox.RankSlack
