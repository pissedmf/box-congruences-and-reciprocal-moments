module

public import BeyondBox.RankSlack.Cells

/-!
# Preserving the actual modulus of a labelled grid
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.TwistParameters BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.RankGrid

open RankSlack

/- The labelled adapter in RankSlack.Cells counts sectors but forgets the
modulus equality. The binding theorem compares each resulting modulus with
the fixed local resolution, so this version retains that equality as well. -/

variable {V ι : Type*} {I : Finset ι} {B : Finset V} {part : V → ℕ} {f : ℕ → V → Prop}
    {g : ℕ → ℕ → ℝ} {e : ℕ × ℕ} {Y P C : ℝ} {q : ℕ}
    (G : Cells I B part f g e Y P C q)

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
theorem grid_with_modulus [Countable ι] [Nonempty ι] [NeZero q] :
    ∃ g' : Plane.Grid B part f g e Y P C, g'.q = q ∧ g'.cells.card = I.card := by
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
  },rfl,card_image_of_injective I ha⟩
  · intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    rw [he]
    exact ordinary (G.lattice i hi) (G.bounded i hi) (G.box i hi) (G.unit i hi)
  · intro n hn
    apply Classical.choice
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    rw [he]
    exact ⟨bijection G ha i hi⟩
  · intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    rw [he]
    exact G.residue i hi
  · intro t
    rw [G.integral,sum_image ha.injOn]
    simp only [he]

end BeyondBox.RankGrid
